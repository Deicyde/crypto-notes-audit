"""Finite set comparison, using the two predicates in note 142 at the pinned revision."""
from itertools import combinations
from pathlib import Path
import sys

source = Path(sys.argv[1]) / "notes/000142-four-sphere-recognition-undecidable/lean/FourSphere"

def check_block(path, first, last, expected):
    lines = (source / path).read_text().splitlines()
    if lines[first-1:last] != expected.strip().splitlines():
        raise ValueError(f"Source text changed at {path} lines {first}–{last}")

check_block("Definitions/Complexes.lean", 54, 56, """
def BistellarMove : Prop := ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ B ∉ K.faces ∧
  (∀ σ, A ⊆ σ → (σ ∈ K.faces ↔ σ ⊂ A ∪ B)) ∧
  ∀ σ, σ ∈ L.faces ↔ (σ ∈ K.faces ∧ ¬A ⊆ σ) ∨ (B ⊆ σ ∧ σ ⊂ A ∪ B)
""")
check_block("Consequences/BistellarMoves.lean", 23, 24, """
def Legal (F : Finset (Finset ℕ)) (A B : Finset ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (∀ σ ∈ F, ¬B ⊆ σ ∧ (A ⊆ σ → σ ⊆ A ∪ B)) ∧ ∀ b ∈ B, (A ∪ B).erase b ∈ F
""")
check_block("Consequences/BistellarMoves.lean", 73, 74, """
def HasApex (F : Finset (Finset ℕ)) : Prop :=
  ∃ ρ ∈ F, ∃ v ∈ ρ, ∀ σ ∈ F, ∀ i ∈ σ, ∀ j ∈ σ, ({v, i, j} : Finset ℕ) ∈ F
""")

def proper(U):
    return {frozenset(s) for k in range(len(U)) for s in combinations(U, k)}

def link(K, A, B):
    containing = {s for s in K if A <= s}
    return bool(A and B) and not A & B and B not in K and containing == {A | t for t in proper(B)}

def legal(K, A, B):
    U = A | B
    return (bool(A and B) and not A & B and
            all(not B <= s and (not A <= s or s <= U) for s in K) and
            all(U - {b} in K for b in B))

def flip(K, A, B):
    return {s for s in K if not A <= s} | {s for s in proper(A | B) if B <= s}

def step(K, A, B, delta):
    assert link(K, A, B) and legal(K, A, B)
    L = flip(K, A, B)
    assert all(s - {v} in L for s in L for v in s)
    assert link(L, B, A) and legal(L, B, A)
    assert flip(L, B, A) == K and len(L) == len(K) + delta
    return L

def apices(K):
    return {v for v in frozenset().union(*K)
            if all(frozenset([v, i, j]) in K for s in K for i in s for j in s)}

def facets(K):
    return sorted((s for s in K if len(s) == 5), key=lambda x: sorted(x))

def pairs(K):
    for f in facets(K):
        for g in facets(K):
            if len(f & g) == 4:
                yield f, g

def block(K, f, g, z):
    B = (g - f) | {z}
    assert not link(K, f & g, B) and not legal(K, f & g, B)
    L = step(K, f, frozenset([z]), 30)
    return L, step(L, f & g, B, 12)

if not __debug__:
    raise ValueError("Assertions are required")
print("Pinned source predicates matched at three locations.")
for vertices in [range(6), [2, 31, 147, 190, 999, 100001]]:
    K = proper(frozenset(vertices))
    assert len(K) == 63 and len(apices(K)) == 6
    count = 0
    for f, g in pairs(K):
        L, M = block(K, f, g, max(vertices) + 19)
        assert len(L) == 93 and apices(L) == f and len(M) == 105
        count += 1
    assert count == 30
    print(f"Maximum vertex {max(vertices)}. All {count} ordered adjacent pairs gave 63 -> 93 -> 105.")
    print("Each 93-face intermediate has five apex witnesses and cannot be a 63-face target.")
for k in range(24, 64):
    a, b = next((a, b) for b in range(5) for a in range(k//5+1) if 5*a+7*b == k)
    K = proper(frozenset(range(6)))
    for i in range(a+b):
        f, g = next(pairs(K))
        K = block(K, f, g, 6+i)[1] if i < b else step(K, f, frozenset([6+i]), 30)
    assert len(K) == 63 + 6*k
print("Iterated padding and local inverses checked for all 40 gaps from 144 to 378 in steps of six.")
