module
public import ConvexUnfolding.Nets.TheoremT.ActualSourceRows
public import ConvexUnfolding.Nets.Fibers.ScoreBase
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows
public import ConvexUnfolding.Nets.TheoremT.SourceSpokeReserve

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A baseline leaf pays the whole source-port displacement, with a strict
reserve after both the baseline square-root error and the source error.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.SourceMassBounds ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.TheoremT

def lowerDirection (r : Nat) : Point Rat := (rootSign r/2,centerY/2)
def lowerLeafDot (r : Nat) : Rat := dot (lowerDirection r) (sub circumC (rootPoint r))
def upperPort (r : Nat) := if r=0 then 2 else 1

def phaseVelocity (P : Nat → Q2) (a b : Rat) (m n p : Q2) (i : Nat) :=
  phaseAt ((sourcePhases P a b m.1 m.2 n.1 n.2).getD i (0,(0,0))) p

theorem lower_root_constants (r : Nat) (hr : r<2) :
    1/4≤lowerLeafDot r ∧ lowerLeafDot r≤1 ∧ Box (lowerDirection r) 1 ∧ Box (rootPoint r) 8 ∧
    (rootSign r=1 ∨ rootSign r= -1) ∧
    rootSign r*det (lowerDirection r) (sub
      (phaseVelocity fpPt nuC (3*nuC) (scale2 nuC circumC) (scale2 (3*nuC) circumC) (rootPoint r) (upperPort r))
      (phaseVelocity fpPt nuC (3*nuC) (scale2 nuC circumC) (scale2 (3*nuC) circumC) (rootPoint r) 0))=
      nuC*(ReliefSelection.baselineLoad r:Rat)*lowerLeafDot r := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> (unfold Box Bounded; decide +kernel)

theorem lower_source_projection (r : Nat) (hr : r<2) (s0 st E : Rat) (m0 mt : Q2)
    (hE : 0≤E) (hs0 : Bounded (s0-nuC) E) (hst : Bounded (st-3*nuC) E)
    (hm0 : Box (sub2 m0 (scale2 s0 circumC)) (E/4)) (hmt : Box (sub2 mt (scale2 st circumC)) (E/4)) :
    rootSign r*det (lowerDirection r) (sub (phaseVelocity fpPt s0 st m0 mt (rootPoint r) (upperPort r))
       (phaseVelocity fpPt s0 st m0 mt (rootPoint r) 0))≤nuC*(ReliefSelection.baselineLoad r:Rat)*lowerLeafDot r+124*E := by
  obtain ⟨_,_,hdir,hrpt,hsg,href⟩ := lower_root_constants r hr
  let A := phaseVelocity fpPt s0 st m0 mt (rootPoint r)
  let B := phaseVelocity fpPt nuC (3*nuC) (scale2 nuC circumC) (scale2 (3*nuC) circumC) (rootPoint r)
  have clos (i : Nat) (hi : i<3) : Box (sub2 (A i) (B i)) (31*E) :=
    phase_difference_bound8 fpPt s0 st nuC E m0 mt circumC _ hE hs0 hst hm0 hmt root_bounds_checked hrpt i hi
  have ht := clos (upperPort r) (by unfold upperPort; split <;> decide)
  have hb := clos 0 (by decide)
  have hsub := box_sub _ _ _ _ ht hb
  have d := det_box _ _ _ _ hdir hsub
  have eqn : det (lowerDirection r) (sub (A (upperPort r)) (A 0)) - det (lowerDirection r) (sub (B (upperPort r)) (B 0)) =
      det2 (lowerDirection r) (sub2 (sub2 (A (upperPort r)) (B (upperPort r))) (sub2 (A 0) (B 0))) := by
    unfold det det2 sub sub2; grind only
  change rootSign r*det (lowerDirection r) (sub (A (upperPort r)) (A 0))≤_
  change rootSign r*det (lowerDirection r) (sub (B (upperPort r)) (B 0))=_ at href
  unfold Bounded at d
  rcases hsg with h|h <;> rw [h] at href ⊢ <;> grind only

theorem lower_baseline_projection (r T : Nat) (hr : r<2) (ht : 0<T) :
    (nuC*(ReliefSelection.baselineLoad r:Rat)+ReliefSelection.eta T/2)*lowerLeafDot r ≤
    (ReliefSelection.baselineRelief r T*ReliefSelection.baselineRelief r T/ReliefSelection.baselineFactor r)*
      dot (lowerDirection r) (sub (G4.pt r) (G4.pt (L43.baseOf r))) := by
  obtain ⟨hmin,hmax,_⟩ := lower_root_constants r hr
  have hl := SBase.baselineLambda_pos r
  have hmul : ReliefSelection.baselineLambda r*ReliefSelection.desired r T=nuC*(ReliefSelection.baselineLoad r:Rat)+ReliefSelection.eta T := by
    unfold ReliefSelection.desired
    rw [Rat.div_def,Rat.mul_comm,Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt hl),Rat.mul_one]
    rfl
  have epos : 0≤ReliefSelection.eta T := by
    unfold ReliefSelection.eta
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr ht))))
  have er := (ReliefSelection.baseline_assertion r T ht).2
  have tiny : ReliefSelection.eta T/power 60≤ReliefSelection.eta T/2 := by
    simp only [Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left (by decide +kernel) epos
  let k := ReliefSelection.baselineRelief r T*ReliefSelection.baselineRelief r T/ReliefSelection.baselineFactor r
  have hc : nuC*(ReliefSelection.baselineLoad r:Rat)+ReliefSelection.eta T/2≤k*ReliefSelection.baselineLambda r := by
    dsimp only [k]; grind only
  have hc' := Rat.mul_le_mul_of_nonneg_right hc (show 0≤lowerLeafDot r by grind only)
  have pos := SBase.base_pos r (by omega)
  have hroot : G4.pt r=rootPoint r := by rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel
  have hO : G4.O=circumC := by decide +kernel
  have heq : dot (lowerDirection r) (sub (G4.pt r) (G4.pt (L43.baseOf r)))=ReliefSelection.baselineLambda r*lowerLeafDot r := by
    rw [pos,hO,hroot]
    unfold lowerLeafDot dot sub; grind only
  rw [heq]
  simpa only [Rat.mul_assoc,k] using hc'

theorem lower_error_reserve (T L : Nat) (ht : 0<T) : 124*massBudget T L≤ReliefSelection.eta T/16 := by
  have range := budget_factor T L
  have h0 := Rat.le_of_lt (massBudget_bounds T 0 ht).1
  have h1 := Rat.mul_le_mul_of_nonneg_left (radius_le_one L) h0
  rw [←range,Rat.mul_one] at h1
  have scale : 124*massBudget T 0≤ReliefSelection.eta T/16 := by
    have hi : 0≤(T:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr ht))
    have hr : 124*nuC*(1000000:Rat)⁻¹≤nuC*(64:Rat)⁻¹*(16:Rat)⁻¹ := by decide +kernel
    have h := Rat.mul_le_mul_of_nonneg_right hr hi
    unfold massBudget ReliefSelection.eta
    change 124*(nuC/(1000000*(T:Rat)*(2:Rat)^0))≤nuC/(64*(T:Rat))/16
    simp only [Rat.pow_zero,Rat.mul_one,Rat.div_def,Rat.inv_mul_rev]
    grind only
  grind only

theorem lower_scaled_reserve (J L N T : Nat) (ht : 0<T) :
    FwdN.muStar J L N T≤(1/power 300)*(ReliefSelection.eta T/16) := by
  have hp := Rat.natCast_pos.mpr ht
  have h1 : (1:Rat)≤T := by exact_mod_cast ht
  let K : Rat := power 300*power 600*64*16
  have hc : K≤power 1837 := by decide +kernel
  have hs := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (power_pos 1837))
  have hh := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hc (by simpa using hs)) (Rat.le_of_lt hp)
  have hd := Rat.mul_pos (show 0<K by decide +kernel) hp
  have hi := one_div_anti _ _ hd hh
  have lim : FwdN.muStar J L N T≤1/(power 1837*((T:Rat)*(T:Rat))) :=
    Rat.le_trans (show FwdN.muStar J L N T≤_ from Std.min_le_right) Std.min_le_right
  rw [Rat.mul_assoc] at hi
  apply Rat.le_trans lim
  unfold ReliefSelection.eta ReliefSelection.nu
  simp only [K,Rat.div_def,Rat.inv_mul_rev,Rat.one_mul] at hi ⊢
  grind only

#print axioms lower_error_reserve
#print axioms lower_scaled_reserve
#print axioms lower_source_projection
#print axioms lower_baseline_projection
end ConvexUnfolding.SectionK.MixedFaces
