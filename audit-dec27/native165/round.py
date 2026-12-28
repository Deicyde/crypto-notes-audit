"""Use a capped power of two in the pinned quadratic hierarchy argument."""
from pathlib import Path
import subprocess, sys

here=Path(__file__).resolve().parent
source=subprocess.check_output([sys.executable,'-I','-B',here/'consequence.py',sys.argv[1]],text=True)
body=source[source.index('theorem subquadratic '):source.index('theorem Easy.eventuallyEasy')]

def edit(old,new,count=1):
    global body
    assert body.count(old)==count,old
    body=body.replace(old,new)

edit('theorem subquadratic (clock : OneClock)', 'theorem power_quad (easy : ∀ L ∈ NTIME fun n => n, EventuallyEasy L) (clock : Powers)')
edit('((K₀ + 1) * x.length ^ 2)', '(deadline K₀ x.length)')
edit(body[body.index('  let t (n'):body.index('  let s (n')],'''  let t := deadline K₀
  have ht : Constructible t := constructible_deadline K₀
  have lower := lower_deadline K₀
  obtain ⟨V, C₁, K, can⟩ := clock U
  have certifies (x : Input) := can x (t x.length) (lower _) (upper_deadline K₀ x.two_le).2
    ⟨(cap K₀ x.length).log2, rfl⟩
''')
edit('(K₀ + 1)', '(2 * (K₀ + 1))', 3)
edit('    generalize x.length = n','    have two : 2 ≤ x.length := x.two_le\n    generalize x.length = n at two ⊢')
edit('      _ = _ := by dsimp only [t]; ring','''      _ ≤ 2 * (C₁ * (2 * (K₀ + 1) * n ^ 2) + 2 * (K₀ + 1) * n ^ 2 + n * n) := by
          have h : t n ≤ 2 * (K₀ + 1) * n ^ 2 := (upper_deadline K₀ two).1
          linarith only [h, Nat.mul_le_mul_left C₁ h]
      _ = _ := by ring''')
edit('\nend\n','')
edit('theorem exists_hard (clock : OneClock)', 'theorem power_hard (clock : Powers)')
edit('subquadratic easy clock', 'power_quad easy clock')
edit('have computes (x : Input)', 'have computes (x : Input) (large : 2 * (2 * K₀ + 1) ≤ x.length)')
edit('((2 * K₀ + 1) * x.length ^ 2)', '(deadline (2 * K₀) x.length)')
edit('.mono (by linarith [Nat.mul_le_mul_left K₀ one])','.mono (by\n        apply le_trans _ (late (a := 2 * K₀) large)\n        linarith [Nat.mul_le_mul_left K₀ one])')
edit('B + 2 ≤ n :=', 'B + 2 + 2 * (2 * K₀ + 1) ≤ n :=')
edit('slow _ (computes x)', 'slow _ (computes x (by rw [show x.length = n from length]; omega))')
print((here/'Power.lean').read_text())
print(body.rstrip())
print("""
theorem from_powers (clock : Powers) : Separation :=
  let ⟨L, mem, hard⟩ := power_hard clock
  ⟨L, mem, fun easy => hard easy.eventuallyEasy⟩

#print axioms of_speedup
#print axioms constructible_deadline
#print axioms lower_deadline
#print axioms upper_deadline
#print axioms late
#print axioms power_quad
#print axioms power_hard
#print axioms from_powers
end RamLinearTime.Rounded""")
