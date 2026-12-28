"""Build two alternate proofs by omitting row protection, using only the indicated pinned slices."""
from pathlib import Path
import subprocess


def variants(root, pin):
    def lines(name, lo, hi):
        path = f"notes/000214-list-1-2-3-conjecture/lean/List123/{name}.lean"
        text = subprocess.check_output(["git", "-C", root, "show", f"{pin}:{path}"]).decode()
        return "\n".join(text.splitlines()[lo-1:hi]) + "\n"

    def change(text, old, new, n=1):
        assert text.count(old) == n, (old, text.count(old))
        return text.replace(old, new)

    def block(text):
        print("\nsection\nopen Finset MvPolynomial Sum\nnamespace List123\n")
        print(text)
        print("end List123\nend\n")

    # Use the first conclusion of Section 5.6 directly. No protected witness as input.
    base = lines("Refined", 17, 17) + lines("Refined", 101, 117) + lines("Refined", 119, 121)
    for old, new in [
        ("exists_refined_split", "audit_plain_split"),
        (" (j₀ : ι)", ""),
        ("j₀ ∉ univ.map J ∧ ", ""),
        ("hj₀, kept", "kept"),
        ("exists_basis_kept_without", "exists_basis_kept"),
        ("by rwa [hJ, mem_toRight], ", ""),
    ]:
        base = change(base, old, new)
    assert "j₀" not in base
    block(base)

    def redirect(text):
        text = change(text, "exists_refined_split", "audit_plain_split")
        text = change(text, " (Classical.arbitrary ι)", "")
        return change(text, "I, -, hdet, hmon", "I, hdet, hmon")

    count = lines("Criterion", 17, 17) + lines("Criterion", 86, 105)
    block(change(redirect(count), "hasMonomialDividing_of_count_single", "audit_count_single"))
    graph = lines("OneTwoThree", 15, 15) + lines("OneTwoThree", 18, 39)
    for old, new in [
        ("NoIsolatedEdge.hasMonomialDividing", "NoIsolatedEdge.audit_product"),
        ("hG.hasMonomialDividing", "hG.audit_product"),
        ("hasMonomialDividing_of_count_single", "audit_count_single"),
        ("NoIsolatedEdge.exists_weighting", "NoIsolatedEdge.audit_weight"),
        ("hG.exists_weighting", "hG.audit_weight"),
        ("theorem list_one_two_three", "theorem audit_graph"),
    ]:
        graph = change(graph, old, new)
    block(graph)

    square = lines("Splitting", 15, 15) + lines("Splitting", 24, 37) + lines("Splitting", 52, 71)
    square = change(redirect(square), "exists_split_of_hall", "audit_square_hall", 2)
    square = change(square, "HasNonzeroDiagonal.splits", "HasNonzeroDiagonal.audit_splits")
    square = change(square, "h.splits", "h.audit_splits")
    block(change(square, "theorem splitting_theorem", "theorem audit_square"))
