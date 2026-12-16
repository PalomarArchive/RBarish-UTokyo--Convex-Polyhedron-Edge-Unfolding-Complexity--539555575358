module

public import ConvexUnfolding.Bounds.ExponentBounds

/-! The strict gap between sublinear exponents and exponents with a fixed
power saving. These are theorems about rate functions, independent of SAT. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

/-- An integer exponent function is little-o of its argument. -/
def SublinearExponent (f : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ threshold : Nat, ∀ n, threshold ≤ n → k * f n ≤ n

def logarithmicSaving (n : Nat) : Nat := n / ((n+2).log2 + 1)

theorem logarithmicSaving_sublinear : SublinearExponent logarithmicSaving := by
  intro k
  refine ⟨2^k, fun n hn => ?_⟩
  have hlog : k ≤ (n+2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  calc
    k * logarithmicSaving n ≤ ((n+2).log2+1) * logarithmicSaving n :=
      Nat.mul_le_mul_right _ (by omega)
    _ ≤ n := Nat.mul_div_le _ _

private theorem add_one_power_le {x b c p q : Nat} (hb : 0 < b)
    (hx : x^q ≤ c*b^p) : (x+1)^q ≤ (2^q*(c+1))*b^p := by
  cases x with
  | zero =>
    simp only [Nat.zero_add, Nat.one_pow]
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)) (Nat.pow_pos hb)
  | succ x =>
    calc
      (x+1+1)^q ≤ (2*(x+1))^q := Nat.pow_le_pow_left (by omega) _
      _ = 2^q*(x+1)^q := Nat.mul_pow .. 
      _ ≤ 2^q*(c*b^p) := Nat.mul_le_mul_left _ hx
      _ ≤ (2^q*(c+1))*b^p := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

/-- The exponent n/log n exceeds every uniform constant multiple of n^(p/q)
with p<q. The integer powers absorb all rounding and finite initial inputs. -/
theorem logarithmicSaving_no_power_saving {p q : Nat} (hp : p < q) :
    ¬ ∃ C : Nat, ∀ n, (logarithmicSaving n)^q ≤ C*(n+1)^p := by
  rintro ⟨C,hC⟩
  obtain ⟨D,hD⟩ := ScaledClock.logPowerLinear (2*q)
  let A := 2^q*(C+1)
  let K := A^2*D
  let n := K
  let y := n+1
  let l := (n+2).log2+1
  have hy : 0 < y := Nat.succ_pos _
  have hdiv := Nat.div_add_mod' n l
  have hrem : n % l < l := Nat.mod_lt _ (Nat.succ_pos _)
  have hstart : y ≤ (logarithmicSaving n+1)*l := by
    change n+1 ≤ (n/l+1)*l
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hB : (logarithmicSaving n+1)^q ≤ A*y^p :=
    add_one_power_le hy (hC n)
  have hlog : l^(2*q) ≤ D*y := hD n
  have hbound : y^(2*q) ≤ K*y^(2*p+1) := by
    calc
      y^(2*q) ≤ ((logarithmicSaving n+1)*l)^(2*q) := Nat.pow_le_pow_left hstart _
      _ = ((logarithmicSaving n+1)^q)^2 * l^(2*q) := by
        rw [Nat.mul_pow,← Nat.pow_mul, Nat.mul_comm q 2]
      _ ≤ (A*y^p)^2 * (D*y) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hB _) hlog
      _ = K*y^(2*p+1) := by
        dsimp only [K]; rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm p 2,Nat.pow_succ y (2*p)]
        ac_rfl
  have hp' : 2*p+2 ≤ 2*q := by omega
  have hmid : y^(2*p+1)*y ≤ y^(2*q) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right hy hp'
  have hbad : K*y^(2*p+1) < y^(2*p+1)*y := by
    rw [Nat.mul_comm K]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos hy)
  exact (Nat.not_lt_of_ge (Nat.le_trans hmid hbound)) hbad

end ConvexUnfolding.FineGrained
