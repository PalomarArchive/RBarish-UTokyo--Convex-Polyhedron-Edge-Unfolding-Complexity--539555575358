module

public import ConvexUnfolding.Bounds.PowerSaving
public import ConvexUnfolding.Bounds.ExponentSeparation

/-! Transfer of a genuinely little-o face exponent, allowing nonmonotone rate functions. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open Complexity

/-- Maximum of e on indices 0 through n, including both endpoints. -/
private def prefixMax (e : Nat → Nat) : Nat → Nat
  | 0 => e 0
  | n+1 => max (prefixMax e n) (e (n+1))

private theorem prefixMax_mem (e : Nat → Nat) (n : Nat) :
    ∃ m, m ≤ n ∧ prefixMax e n = e m := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih
    by_cases h : prefixMax e n ≤ e (n+1)
    · exact ⟨n+1,Nat.le_refl _,Nat.max_eq_right h⟩
    · exact ⟨m,by omega,(Nat.max_eq_left (by omega)).trans he⟩

private theorem prefixMax_bound (e : Nat → Nat) {m n : Nat} (hm : m ≤ n) :
    e m ≤ prefixMax e n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases h : m ≤ n
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)
    · have : m = n+1 := by omega
      subst m; exact Nat.le_max_right _ _

private def sourceFaceExponent (e : Nat → Nat) (n : Nat) := prefixMax e (1828*(n+1))

private theorem sourceFaceExponent_sublinear {e : Nat → Nat} (he : SublinearExponent e) :
    SublinearExponent (sourceFaceExponent e) := by
  intro j
  obtain ⟨N,hN⟩ := he (3656*j)
  refine ⟨max 1 (j * prefixMax e N),?_⟩
  intro n hn
  obtain ⟨m,hm,hm'⟩ := prefixMax_mem e (1828*(n+1))
  change j*prefixMax e (1828*(n+1)) ≤ n
  rw [hm']
  by_cases h : N ≤ m
  · have hu := hN m h
    rw [Nat.mul_assoc] at hu
    omega
  · exact Nat.le_trans (Nat.mul_le_mul_left j (prefixMax_bound e (by omega : m ≤ N))) (by omega)

/-- A single machine on all target words with an arbitrary sublinear exponent in parsed face count. -/
def SublinearFaceDecider (v : Variant) : Prop :=
  ∃ M : Machine, ∃ e : Nat → Nat, ∃ a d : Nat, SublinearExponent e ∧
    ∀ y, DecidesAt M (targetLanguage v) y (powerBound a d y.length * 2^(e (faceCount y)))

/-- A single machine on all covered width-three instances with a sublinear exponent in n+m. -/
def SublinearSATDecider : Prop :=
  ∃ M : Machine, ∃ e : Nat → Nat, ∃ a d : Nat, SublinearExponent e ∧
    ∀ s : Source3, DecidesAt M (fun x => 0 < BinarySource.count x) s.word
      (powerBound a d s.bits * 2^(e s.size))

/-- A poly(L)·2^o(F) decider gives a poly(source bits)·2^o(n+m) decider.
Taking a finite maximum over smaller face counts handles nonmonotone exponents. -/
theorem sublinear_face_to_sat (v : Variant) (ht : SublinearFaceDecider v) : SublinearSATDecider := by
  obtain ⟨solver,e,a,d,he,hsolve⟩ := ht
  obtain ⟨M,c,k,hM⟩ := decision_query_transfer v solver
  obtain ⟨B,j,hB⟩ := polyTime_output_length geometricQuery_polyTime
  obtain ⟨D,r,hP⟩ := (PolynomialBound.power c k).add
    ((PolynomialBound.power a d).comp (PolynomialBound.power B j))
  refine ⟨M,sourceFaceExponent e,D,r,sourceFaceExponent_sublinear he,?_⟩
  intro s
  have htime := hM s.word _ (hsolve s.query)
  apply htime.mono
  let E := 2^(sourceFaceExponent e s.size)
  have hg : e (faceCount s.query) ≤ sourceFaceExponent e s.size := prefixMax_bound e (query_faces_linear s)
  have hbit : s.query.length ≤ powerBound B j s.bits := hB s.word
  have h₂ : powerBound a d s.query.length * 2^(e (faceCount s.query)) ≤
      powerBound a d (powerBound B j s.bits)*E :=
    Nat.mul_le_mul (powerBound_mono a d hbit) (Nat.pow_le_pow_right (by decide) hg)
  have h₁ : powerBound c k s.bits ≤ powerBound c k s.bits*E :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  calc
    _ ≤ powerBound c k s.bits*E + powerBound a d (powerBound B j s.bits)*E :=
      Nat.add_le_add h₁ h₂
    _ = (powerBound c k s.bits + powerBound a d (powerBound B j s.bits))*E :=
      (Nat.add_mul ..).symm
    _ ≤ powerBound D r s.bits*E := Nat.mul_le_mul_right _ (hP s.bits)

/-- A hypothetical exclusion of sublinear SAT exponents excludes such a face decider for either variant. -/
theorem no_sublinear_face_decider (hard : ¬SublinearSATDecider) (v : Variant) :
    ¬SublinearFaceDecider v := fun h => hard (sublinear_face_to_sat v h)

#print axioms sublinear_face_to_sat
#print axioms no_sublinear_face_decider
end ConvexUnfolding.FineGrained
