"""Validate the coverage tables and review register against pinned Git objects.

Run with Python 3.10 or later. This is a source and accounting check, not Lean.
"""
from collections import Counter
import csv
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

AUDIT = Path(__file__).resolve().parents[1]
LAST_FINDING = 93
PIN = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def tables(name):
    with (AUDIT / 'results' / name).open(encoding='utf-8', newline='') as data:
        return list(csv.DictReader(data, delimiter='\t'))


def register():
    def rows(doc):
        text = (AUDIT / doc).read_text(encoding='utf-8')
        records = [line.split('|', 4) for line in text.splitlines() if re.match(r'^\| \d+ \|', line)]
        if doc == 'FINDINGS.md':
            records = [r for r in records if int(r[1]) <= LAST_FINDING]
        require([int(row[1]) for row in records] == list(range(1, LAST_FINDING + 1)), doc)
        return records

    original = rows('FINDINGS.md')
    review = rows('final-review/REGISTER.md')
    for a, b in zip(original, review):
        require(a[2].replace('](', '](../') == b[2], (a[1], 'incorrect evidence link'))
        require(b[4].strip(' |'), (a[1], 'missing conclusion'))
        for target in re.findall(r'\]\(([^)]+)\)', b[2] + b[4]):
            local = unquote(target.partition('#')[0])
            require((AUDIT / 'final-review' / local).is_file(), (a[1], local))
    counts = Counter(b[3].strip() for b in review)
    require(set(counts) == {'Qualify', 'Correct', 'Scope', 'Reporting', 'Open'}, counts)
    print('Findings and linked dispositions:', len(review))
    for label in ('Qualify', 'Correct', 'Scope', 'Reporting', 'Open'):
        print(f'  {label}: {counts[label]}')


def upstream(source):
    git = ['git', '--no-replace-objects', '-C', str(source)]
    paths = subprocess.check_output(git + ['ls-tree', '-rz', '--name-only', PIN, '--', 'notes']).decode().split('\0')
    files = Counter(p.split('/')[1] for p in paths if p.endswith('.lean'))
    projects = {p.split('/')[1]: p for p in paths if re.fullmatch(r'notes/[^/]+/lean/project.json', p)}
    coverage = {r['Source directory']: r for r in tables('coverage.tsv') if r['Note or directory'] != 'tools'}
    directories = {p.split('/')[1] for p in paths if p}
    require(set(coverage) == directories - {'000000-readme'}, 'note directories differ')
    for folder, row in coverage.items():
        require(int(row['Tracked Lean files']) == files[folder], folder)
    print(f'Pinned source: {PIN}')
    print(f'Note directories: {len(coverage)}. Tracked Lean files under notes/: {sum(files.values()):,}.')
    with subprocess.Popen(git + ['cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as gitfiles:
        @lru_cache(maxsize=512)
        def read(name):
            require(name.startswith('notes/') and '\n' not in name, name)
            gitfiles.stdin.write(f'{PIN}:{name}\n'.encode())
            gitfiles.stdin.flush()
            header = gitfiles.stdout.readline().split()
            require(len(header) == 3 and header[1] == b'blob', name)
            data = gitfiles.stdout.read(int(header[2]))
            require(gitfiles.stdout.read(1) == b'\n', name)
            return data.decode('utf-8').splitlines()

        def locate(link, identifier, allow_attribute=False):
            file, raw = link.rsplit('#L', 1)
            n = int(raw)
            lines = read(file)
            require(1 <= n <= len(lines), link)
            text = lines[n - 1]
            if allow_attribute and text.lstrip().startswith('@[') and n < len(lines):
                text += ' ' + lines[n]
            require(identifier and identifier in text, (link, identifier))

        expected = Counter()
        for folder, project in sorted(projects.items()):
            groups = json.loads('\n'.join(read(project)))['checks']
            row = coverage[folder]
            require(len(groups) == int(row['Paper groups']), project)
            for role, column in [('theorems', 'Named paper entries'), ('steps', 'Supporting steps')]:
                total = 0
                for group, info in groups.items():
                    for name in info.get(role, []):
                        expected[folder[:6], group, role, name] += 1
                        total += 1
                require(total == int(row[column] or 0), (folder, column))
        entries = tables('map-all.tsv')
        keys = Counter((r['Note'], r['Group'], r['Role'], r['Name']) for r in entries)
        require(expected == keys and max(keys.values()) == 1, 'registry and map disagree or repeat an entry')
        matches = Counter()
        for record in entries:
            pieces = record['Name'].split('.')
            generated = record['Source match'] == 'Generated step site'
            if generated:
                require(record['Role'] == 'steps' and pieces[-1] == 'efficient', record)
            locate(record['Declaration'], pieces[-2] if generated else pieces[-1], True)
            if record['Role'] == 'theorems':
                locate(record['Statement'], record['Type'].split('.')[-1])
            matches[record['Source match']] += 1
        gitfiles.stdin.close()
        require(gitfiles.wait() == 0, 'git cat-file')
    print(f'Paper projects: {len(projects)}. Groups: {len({key[:2] for key in keys})}. Registry entries: {len(keys):,}.')
    for k, n in sorted(matches.items()):
        print(f'  {k}: {n:,}')
    modules = (AUDIT / 'rebuild/built.txt').read_text().splitlines()
    require(len(modules) == len(set(modules)) == int(coverage['000014-standards']['Build subset (modules)']), 'standards list')
    print('Distinct entries in the earlier standards build list:', len(modules))
    print('All registry keys and recorded source locations matched. No proof bodies checked by this script.')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('Usage: python3 final-review/check.py /path/to/crypto-notes')
    upstream(Path(sys.argv[1]))
    register()
