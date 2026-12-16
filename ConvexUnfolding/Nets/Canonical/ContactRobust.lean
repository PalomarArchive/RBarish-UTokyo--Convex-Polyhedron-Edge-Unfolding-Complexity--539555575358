module

public import ConvexUnfolding.Nets.Canonical.ContactMargin
public import ConvexUnfolding.Nets.PropW.Expansion

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Strict contact signs survive the selected-height remainder

The inherited contact predicate is preserved whenever each row changes by
less than the checked dyadic margin. This theorem is applied below to the
literal nominal field, using the quantitative relief-height estimate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW

theorem checkedSign_perturb (C : Nat → Rat) (b : Bool) (hb : checkedSign C=some b)
    (N T : Nat) (hT : 1≤T) (y : Rat)
    (he : (y-slotRowValue C (boxParameter N T)).abs<rowMargin T) :
    y≠0 ∧ (b=true → 0<y) := by
  have hm := rowMarginCheck_sound C b (checkedSign_sound C b hb) N T hT
  have ha := le_abs (y-slotRowValue C (boxParameter N T))
  have hl := neg_abs_le (y-slotRowValue C (boxParameter N T))
  cases b
  · change rowMargin T≤(-1)*slotRowValue C (boxParameter N T) at hm
    refine ⟨?_,by intro h; cases h⟩
    grind
  · change rowMargin T≤1*slotRowValue C (boxParameter N T) at hm
    have hp : 0<y := by grind
    exact ⟨Rat.ne_of_gt hp,fun _ => hp⟩

theorem contactMarginCheck_perturb (V : Nat → Nat → Nat → Q2) (c : ContactCode)
    (hc : contactMarginCheck V c=true) (N T : Nat) (hT : 1≤T) (actual : Row → Rat)
    (he : ∀ a, a∈c.2.2.2 →
      (actual (contactRow c a)-slotRowValue (contactCoefficients V c a) (boxParameter N T)).abs<rowMargin T) :
    acceptFirstOrder (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2) actual=true := by
  unfold contactMarginCheck at hc
  unfold CanB.expectC
  split
  · rfl
  · rename_i h0
    rw [ite_eq_right h0] at hc
    simp only [Bool.and_eq_true] at hc
    split
    · rename_i h1
      rw [ite_eq_left h1] at hc
      apply CanB.accept_point
      · intro r hr
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hc.1 a ha)
        exact (checkedSign_perturb (contactCoefficients V c a) b hb N T hT _ (he a ha)).1
      · have hp := hc.2
        simp only [List.any_eq_true,beq_iff_eq] at hp
        obtain ⟨a,ha,hsg⟩ := hp
        exact ⟨contactRow c a,List.mem_map.mpr ⟨a,ha,rfl⟩,
          (checkedSign_perturb (contactCoefficients V c a) true hsg N T hT _ (he a ha)).2 rfl⟩
    · rename_i h1
      rw [ite_eq_right h1] at hc
      apply CanB.accept_edge
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      have hs : checkedSign (contactCoefficients V c a)=some true := by
        simpa only [beq_iff_eq] using List.all_eq_true.mp hc.2 a ha
      exact (checkedSign_perturb (contactCoefficients V c a) true hs N T hT _ (he a ha)).2 rfl

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.contactMarginCheck_perturb
