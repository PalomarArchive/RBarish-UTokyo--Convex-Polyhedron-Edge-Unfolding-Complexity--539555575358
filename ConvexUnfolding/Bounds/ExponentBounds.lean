module

public import Init.Data.Nat.Lemmas
public import Lean.Elab.Tactic.Omega

/-! Integer exponent arithmetic for fine-grained reductions. If `q > 0`,
`ScaledClock p q size bits time` represents polynomial bit overhead times
`2^{O((size+1)^{p/q})}`. The constants are uniform over every input. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

/-- A polynomial factor in the complete input length and a power bound on the
integer exponent. No real logarithm or rounding convention is needed. -/
def ScaledClock {α : Type u} (p q : Nat) (size bits time : α → Nat) : Prop :=
  ∃ A d C : Nat, ∀ x, ∃ e : Nat,
    time x ≤ A * (bits x + 1)^d * 2^e ∧ e^q ≤ C * (size x + 1)^p

namespace ScaledClock

variable {α : Type u} {β : Type v} {p q : Nat} {size bits time : α → Nat}

theorem comp (h : ScaledClock p q size bits time) (f : β → α) :
    ScaledClock p q (fun x => size (f x)) (fun x => bits (f x)) (fun x => time (f x)) := by
  obtain ⟨a,d,c,h⟩ := h
  exact ⟨a,d,c,fun x => h (f x)⟩

theorem monoTime (h : ScaledClock p q size bits time) {t : α → Nat}
    (ht : ∀ x, t x ≤ time x) : ScaledClock p q size bits t := by
  obtain ⟨a,d,c,h⟩ := h
  refine ⟨a,d,c,fun x => ?_⟩
  obtain ⟨e,he,hs⟩ := h x
  exact ⟨e,Nat.le_trans (ht x) he,hs⟩

private theorem add_one_bound {m c y : Nat} (h : m ≤ c*y) (hy : 0 < y) :
    m+1 ≤ (c+1)*y := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Pull back the polynomial factor along a polynomial bound on encoded size. -/
theorem replaceBits (h : ScaledClock p q size bits time) {sourceBits : α → Nat}
    {B j : Nat} (hb : ∀ x, bits x ≤ B * (sourceBits x + 1)^j) :
    ScaledClock p q size sourceBits time := by
  obtain ⟨a,d,c,h⟩ := h
  refine ⟨a*(B+1)^d,j*d,c,fun x => ?_⟩
  obtain ⟨e,he,hs⟩ := h x
  have hsize := add_one_bound (hb x) (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨e,Nat.le_trans he ?_,hs⟩
  calc
    a*(bits x+1)^d*2^e ≤ a*((B+1)*(sourceBits x+1)^j)^d*2^e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _))
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl

theorem addPoly (h : ScaledClock p q size bits time) (P k : Nat) :
    ScaledClock p q size bits (fun x => P*(bits x+1)^k + time x) := by
  obtain ⟨a,d,c,h⟩ := h
  refine ⟨P+a,k+d,c,fun x => ?_⟩
  obtain ⟨e,he,hs⟩ := h x
  have hk : (bits x+1)^k ≤ (bits x+1)^(k+d) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hd : (bits x+1)^d ≤ (bits x+1)^(k+d) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  refine ⟨e,?_,hs⟩
  calc
    P*(bits x+1)^k + time x ≤ P*(bits x+1)^(k+d) + a*(bits x+1)^(k+d)*2^e :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hk)
        (Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)))
    _ ≤ P*(bits x+1)^(k+d)*2^e + a*(bits x+1)^(k+d)*2^e :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) _
    _ = _ := by simp only [Nat.add_mul]

/-- A fixed polynomial in the running time preserves the fractional exponent. -/
theorem powOverhead (h : ScaledClock p q size bits time) (k : Nat) :
    ScaledClock p q size bits (fun x => (time x+1)^k) := by
  obtain ⟨a,d,c,h⟩ := h
  refine ⟨(a+1)^k,d*k,k^q*c,fun x => ?_⟩
  obtain ⟨e,he,hs⟩ := h x
  have hpositive : 0 < (bits x+1)^d * 2^e :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.two_pow_pos _)
  rw [Nat.mul_assoc] at he
  refine ⟨k*e,?_,?_⟩
  · calc
      (time x+1)^k ≤ ((a+1)*((bits x+1)^d*2^e))^k :=
        Nat.pow_le_pow_left (add_one_bound he hpositive) k
      _ = _ := by simp only [Nat.mul_pow, ← Nat.pow_mul]; rw [Nat.mul_comm e k]; ac_rfl
  · rw [Nat.mul_pow, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hs

/-- A linear increase in the target parameter preserves p/q. -/
theorem face (h : ScaledClock p q size bits time) {s : α → Nat} {K : Nat}
    (hN : ∀ x, size x ≤ K*(s x+1)) : ScaledClock p q s bits time := by
  obtain ⟨a,d,c,h⟩ := h
  refine ⟨a,d,c*(K+1)^p,fun x => ?_⟩
  obtain ⟨e,he,hs⟩ := h x
  have hsize := add_one_bound (hN x) (Nat.succ_pos _)
  refine ⟨e, he, Nat.le_trans hs ?_⟩
  calc
    c*(size x+1)^p ≤ c*((K+1)*(s x+1))^p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

private theorem one_add_le_two_pow (j : Nat) : j+1 ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

/-- Any fixed power of a logarithm costs at most one linear factor. -/
theorem logPowerLinear (k : Nat) :
    ∃ C : Nat, ∀ n : Nat, ((n+2).log2+1)^k ≤ C*(n+1) := by
  cases k with
  | zero => exact ⟨1,fun n => by simp⟩
  | succ k =>
    let h := k+1
    refine ⟨h^h*2,fun n => ?_⟩
    let v := (n+2).log2
    have hr : v % h < h := Nat.mod_lt _ (Nat.succ_pos _)
    have hdiv := Nat.div_add_mod v h
    have hsmall : v+1 ≤ h*(v/h+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hlog : 2^v ≤ n+2 := (Nat.le_log2 (by omega)).mp (Nat.le_refl v)
    change (v+1)^h ≤ h^h*2*(n+1)
    calc
      (v+1)^h ≤ (h*(v/h+1))^h := Nat.pow_le_pow_left hsmall _
      _ ≤ (h*2^(v/h))^h :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left h (one_add_le_two_pow _)) _
      _ = h^h * 2^(v/h*h) := by rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ h^h * 2^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
      _ ≤ h^h * (n+2) := Nat.mul_le_mul_left _ hlog
      _ ≤ h^h * (2*(n+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [Nat.mul_assoc]

/-- A cubic increase with a squared-log overhead transforms a target exponent
p/q into the source exponent (6p+1)/(2q). In particular 3p<q gives an exponent
strictly less than one even with logarithmic factors in the reduction. -/
theorem bit (h : ScaledClock p q size bits time) {s : α → Nat} {K : Nat}
    (hN : ∀ x, size x ≤ K*(s x+1)^3*((s x+2).log2+1)^2) :
    ScaledClock (6*p+1) (2*q) s bits time := by
  obtain ⟨a,d,c,h⟩ := h
  obtain ⟨D,hD⟩ := logPowerLinear (4*p)
  refine ⟨a,d,c^2*(K+1)^(p*2)*D,fun x => ?_⟩
  obtain ⟨e,he,hs⟩ := h x
  let n := s x
  let l := (n+2).log2+1
  have hn := hN x
  change size x ≤ K*(n+1)^3*l^2 at hn
  rw [Nat.mul_assoc] at hn
  have hn' := add_one_bound hn (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _))
    (Nat.pow_pos (Nat.succ_pos _)))
  have he' := Nat.le_trans hs (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn' p))
  have hr : ((n+1)^3*l^2)^(p*2) = (n+1)^(6*p) * l^(4*p) := by
    simp only [Nat.mul_pow, ← Nat.pow_mul]
    rw [show 3*(p*2)=6*p by omega, show 2*(p*2)=4*p by omega]
  refine ⟨e,he,?_⟩
  calc
    e^(2*q) = (e^q)^2 := by rw [← Nat.pow_mul, Nat.mul_comm q 2]
    _ ≤ (c*((K+1)*((n+1)^3*l^2))^p)^2 := Nat.pow_le_pow_left he' _
    _ = (c^2*(K+1)^(p*2)) * ((n+1)^(6*p)*l^(4*p)) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, hr]; ac_rfl
    _ ≤ (c^2*(K+1)^(p*2)) * ((n+1)^(6*p)*(D*(n+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hD n))
    _ = (c^2*(K+1)^(p*2)*D)*(n+1)^(6*p+1) := by rw [Nat.pow_succ (n+1) (6*p)]; ac_rfl

theorem bitExponent_lt {p q : Nat} (h : 3*p < q) : 6*p+1 < 2*q := by omega

end ScaledClock

end ConvexUnfolding.FineGrained
