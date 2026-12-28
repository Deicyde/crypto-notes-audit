import TrimBundle

/- Use the actual machine-level list generator. Filtering before
renumbering removes the two unused color tags in every application. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing

def keepWord (q : ℕ) (x : Word) : Bool :=
  !((x.getD 0 9 == 0) && (x.getD 3 9 == 3) && ((x.getD 4 9 == 0) || (x.getD 4 9 == q)))

def step (q K : ℕ) (L : Listing ℕ) : Listing ℕ :=
  renumber ((liftedVars q K L).filter (keepWord q), liftedClauses q K L)

def build (d k n : ℕ) : Listing ℕ :=
  (step (shares k n) (height k n))^[d] (renumber (ordering (shares k n)))

def output (d k n : ℕ) : Listing ℕ :=
  step k (Lift.rows k (2^14*k)) (build d k n)

def emit (d k n : ℕ) := (output d (max k 1) (max n (max k 2))).toCNF

theorem build_succ {d k n : ℕ} :
    build (d+1) k n = step (shares k n) (height k n) (build d k n) :=
  Function.iterate_succ_apply' _ _ _
#print axioms build_succ
end Print173
