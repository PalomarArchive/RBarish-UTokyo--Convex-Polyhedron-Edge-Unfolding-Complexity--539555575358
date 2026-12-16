module

public import ConvexUnfolding.Formula.CountingPower
public import ConvexUnfolding.Bounds.SublinearFaces
public import ConvexUnfolding.Bounds.SATProfile
public import ConvexUnfolding.Machines.CountRecovery
public import ConvexUnfolding.Development.MaskUpper
public import ConvexUnfolding.Bounds.BitRate

/-! Fine-grained classification for the two registered convex edge-unfolding models. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity MaskEnumeration

/-- Every fixed power below one in the number of faces contradicts the stated SAT hypothesis. -/
theorem face_power_bounds (h : SATPowerHypothesis) (v : Variant) {p q : Nat} (hp : p < q) :
    (¬ TargetDecisionClock v faceCount p q) ∧ (¬ TargetCountingClock v faceCount p q) :=
  ⟨no_face_decider h v hp, no_face_counter h v hp⟩

/-- Every fixed power below one third in the full encoding length contradicts that hypothesis. -/
theorem bit_power_bounds (h : SATPowerHypothesis) (v : Variant) {p q : Nat} (hp : 3*p < q) :
    (¬ TargetDecisionClock v List.length p q) ∧ (¬ TargetCountingClock v List.length p q) :=
  ⟨no_bit_decider h v hp, no_bit_counter h v hp⟩

/-- On every input each variant has a physical decider and a canonical exact counter.
Both running times are bounded by two to a sublinear exponent, with the explicit
rate A*(L+1)/(floor(log₂ L)+1). -/
theorem subexponential_algorithms (v : Variant) :
    ∃ (D N : Machine) (A : Nat), SublinearExponent (bitRate A) ∧
      (∀ x, DecidesAt D (targetLanguage v) x (2^(bitRate A x.length))) ∧
      CountsWithin N (targetCount v) (fun x => 2^(bitRate A x.length)) := by
  have hc : CountUpper (targetCount v) :=
    by cases v <;> first | exact weak_upper_count | exact strong_upper_count
  have hd : DecisionUpper (targetCount v) :=
    by cases v <;> first | exact weak_upper_decision | exact strong_upper_decision
  obtain ⟨N,c,k,hn⟩ := hc
  obtain ⟨D,d,j,hd⟩ := hd
  obtain ⟨B,hB⟩ := enumClock_le_bitRate c k
  obtain ⟨C,hC⟩ := enumClock_le_bitRate d j
  have mono (a b L : Nat) (h : a ≤ b) : 2^(bitRate a L) ≤ 2^(bitRate b L) :=
    Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (Nat.mul_le_mul_right (L+1) h))
  refine ⟨D,N,max B C,bitRate_sublinear _,?_,?_⟩
  · intro x
    obtain ⟨t,u,ht,hr⟩ := hd x
    have bound := Nat.le_trans (Nat.le_trans ht (hC _)) (mono C _ _ (Nat.le_max_right B C))
    exact ⟨_,u,run_mono D bound _ _ hr, decide_eq_true_iff.trans (targetLanguage_iff v x).symm⟩
  · intro x
    obtain ⟨t,u,ht,hr,hvalue,hcan⟩ := hn x
    exact ⟨t,u,Nat.le_trans (Nat.le_trans ht (hB _)) (mono B _ _ (Nat.le_max_left B C)),hr,hcan,hvalue⟩

end ConvexUnfolding.FineGrained
