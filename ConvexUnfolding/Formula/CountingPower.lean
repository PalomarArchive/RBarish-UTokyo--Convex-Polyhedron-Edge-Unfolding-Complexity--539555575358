module

public import ConvexUnfolding.Machines.CountClock
public import ConvexUnfolding.Bounds.PowerSaving

/-! A numeric counter for either target yields the corresponding decision bound.
The counter may return any binary representation of the exact numeric answer. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity TargetRuntime.BinaryArithmetic

/-- Uniform exact counting on all words. Both halt flags and redundant high zeroes
are allowed. The clock bounds actual single-tape steps. -/
def TargetCountingClock (v : Variant) (size : Word → Nat) (p q : Nat) : Prop :=
  ∃ M : Machine, ∃ clock : Word → Nat,
    (∀ x, ∃ t a u, t ≤ clock x ∧ runInput M t x = some (a,u) ∧ value u.output = targetCount v x) ∧
    ScaledClock p q size List.length clock

private theorem positivity_clock {size clock : Word → Nat} {p q : Nat}
    (h : ScaledClock p q size List.length clock) :
    ScaledClock p q size List.length (fun x => 3*clock x + x.length + 1) := by
  obtain ⟨A,d,C,hA⟩ := h.addPoly 1 1
  refine ⟨3*A,d,C,fun x => ?_⟩
  obtain ⟨e,he,he'⟩ := hA x
  simp only [Nat.pow_one, Nat.one_mul] at he
  refine ⟨e,?_,he'⟩
  calc
    3*clock x+x.length+1 ≤ 3*(x.length+1+clock x) := by omega
    _ ≤ 3*(A*(x.length+1)^d*2^e) := Nat.mul_le_mul_left _ he
    _ = _ := by ac_rfl

theorem target_counting_implies_decision {v : Variant} {size : Word → Nat} {p q : Nat}
    (h : TargetCountingClock v size p q) : TargetDecisionClock v size p q := by
  obtain ⟨M,t,hm,hc⟩ := h
  refine ⟨countToDecision M, fun x => 3*t x+x.length+1, ?_, positivity_clock hc⟩
  intro x
  obtain ⟨k,d,hk,hd⟩ := clocked_count_positivity (targetCount v) t M hm x
  refine ⟨_,d,run_mono _ hk _ _ hd,?_⟩
  exact decide_eq_true_iff.trans (targetLanguage_iff v x).symm

theorem no_face_counter (h : SATPowerHypothesis) (v : Variant) {p q : Nat} (hp : p < q) :
    ¬ TargetCountingClock v faceCount p q :=
  fun count => no_face_decider h v hp (target_counting_implies_decision count)

theorem no_bit_counter (h : SATPowerHypothesis) (v : Variant) {p q : Nat} (hp : 3*p < q) :
    ¬ TargetCountingClock v List.length p q :=
  fun count => no_bit_decider h v hp (target_counting_implies_decision count)

end ConvexUnfolding.FineGrained
