"""Check the transcript reader against the real run and altered copies of its log only."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_replay import check

HERE = Path(__file__).resolve().parent


class TranscriptTest(unittest.TestCase):
    def test_real_run(self):
        with redirect_stdout(StringIO()) as out:
            check(HERE / 'note18.log')
        self.assertEqual(out.getvalue(), (HERE / 'replay-summary.log').read_text())

    def test_incomplete_or_inconsistent(self):
        log = (HERE / 'note18.log').read_text()
        edits = [
            ('CHECK_RESULT ', 'MISSING '),
            ('"scope": "project"', '"scope": "selected"'),
            ('"project_coverage": "confirmed"', '"project_coverage": "not_confirmed"'),
            ('"exit_code": 0', '"exit_code": 1'),
            ('GROUP general ', 'GROUP main '),
            ('PASS ThreeXors.Paper.main_theorem ', 'MISSING ThreeXors.Paper.main_theorem '),
            (': ThreeXors.Paper.MainTheorem ', ': WrongStatement '),
            ('PROOF-ONLY ThinTables.dimension ', 'MISSING ThinTables.dimension '),
            ('AXIOMS propext ', 'AXIOMS extra propext '),
            ('CONTROL the wrong proof was rejected', 'CONTROL FAILED'),
            ('built 37 of 37 modules', 'built 36 of 37 modules'),
            ('DONE bad=0', 'DONE bad=1'),
        ]
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / 'changed.log'
            for old, new in edits:
                with self.subTest(change=old):
                    self.assertIn(old, log)
                    path.write_text(log.replace(old, new, 1))
                    with self.assertRaisesRegex(SystemExit, '^Unconfirmed:'):
                        check(path)


if __name__ == '__main__':
    unittest.main()
