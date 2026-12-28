import Init

/- All bounds use denominator 10^25. The probability estimates, the
   bounded-differences argument and the graph facts are separate inputs. -/
namespace BisectionDrift

def D : Nat := 10 ^ 25
def margin : Nat := D / 2 ^ 24
def mass (n : Nat) : Nat := n * (10 ^ 9 - 2)^2 - 10 ^ 13

/-- Upper bound on twice the fraction cut before balancing. -/
def twoCut : Nat := 3 * (D - mass 4599419 - mass 4599387) + 2 * margin

theorem norm : margin * 2 ^ 24 = D ∧
    525000 - 2 * (2 ^ 18 + 241) = 230 ∧
    2 ^ 174 * (2 * 9^2) * (2 ^ 24)^2 < 2 ^ 230 ∧
    2^94 * 10^8 < 73 * 2^115 := by decide +kernel

theorem decimal :
    73 * 10^17 + D / 2 + margin < mass 5000008 ∧
    D / 2 + margin < 237 * 10^17 + mass 4999977 ∧
    twoCut + 6 * (69 * 10^18) < 2 * (1202 * 10^21) := by decide +kernel

/-- Consequences for integer red counts x, initial cuts k, final cuts f
    and number of changed vertices m on the concentration event. -/
theorem counts (n x k f m : Nat) (pos : 0 < n)
    (red : mass 5000008 * n ≤ D * x + margin * n)
    (blue : mass 4999977 * n + D * x ≤ D * n + margin * n)
    (cuts : 2 * D * k ≤ twoCut * n)
    (changes : 10^7 * m ≤ 69 * n) (degree : f ≤ k + 3*m) :
    73*n + (10^8 / 2)*n < 10^8*x ∧
    10^8*x < 237*n + (10^8 / 2)*n ∧
    10000*f < 1202*n := by
  have low : (73*10^17 + D/2 + margin) * n < mass 5000008 * n :=
    Nat.mul_lt_mul_of_pos_right decimal.1 pos
  have high : (D/2 + margin) * n < (237*10^17 + mass 4999977) * n :=
    Nat.mul_lt_mul_of_pos_right decimal.2.1 pos
  have room : (twoCut + 6*(69*10^18)) * n < (2*(1202*10^21)) * n :=
    Nat.mul_lt_mul_of_pos_right decimal.2.2 pos
  simp only [Nat.add_mul] at low high room
  unfold D at *
  omega

#print axioms norm
#print axioms decimal
#print axioms counts

end BisectionDrift
