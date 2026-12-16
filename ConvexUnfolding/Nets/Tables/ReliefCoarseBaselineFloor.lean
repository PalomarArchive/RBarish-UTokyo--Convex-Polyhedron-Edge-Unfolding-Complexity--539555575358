module
public import ConvexUnfolding.Nets.Heights.ReliefSelection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Uniform square error of the three rounded baseline reliefs
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

private theorem baseline_square_aux (K : Rat) (tau T : Nat) (hK : 0<K) (hT : 1≤T)
    (hU : K*(nu*((tau:Rat)+1/64))<(1/power 351)*(1/power 351))
    (hL : 384*(1/power 2048)≤K*nu) :
    let q := K*(nu*(tau:Rat)+nu/(64*(T:Rat)))
    let r := SourceRounding.floorSqrt q (2048+8*bitLength T)
    0≤q-r*r ∧ q-r*r≤(3/power 2048)*(1/(T:Rat)) := by
  dsimp only
  have hb := relief_bounds K tau T hK hT hU hL
  generalize hp : 2048+8*bitLength T = p at hb ⊢
  have hTq : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  generalize hw : 1/(T:Rat) = w
  have hwT : w*(T:Rat)=1 := by rw [← hw, Rat.div_mul_cancel hT0]
  have hw0 : 0<w := by rw [← hw]; exact inverse_positive _ (by grind)
  have hnu : 0<nu := inverse_positive _ (power_pos 600)
  have he : nu/(64*(T:Rat))=nu*w/64 := by
    rw [← hw]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; grind
  rw [he] at hb ⊢
  generalize hq : K*(nu*(tau:Rat)+nu*w/64) = q at hb ⊢
  have hKnu : 0<K*nu := Rat.mul_pos hK hnu
  have htau : (0:Rat)≤(tau:Rat) := by exact_mod_cast Nat.zero_le tau
  have hKnut : 0≤K*nu*(tau:Rat) := Rat.mul_nonneg (Rat.le_of_lt hKnu) htau
  have hKnuw : 0<K*nu*w := Rat.mul_pos hKnu hw0
  have hq' : q=K*nu*(tau:Rat)+K*nu*w/64 := by rw [← hq]; grind
  have hq0 : 0≤q := by grind
  obtain ⟨hlo,hhi⟩ := hb
  obtain ⟨he0,he1⟩ := SourceRounding.floorSqrt_error q p hq0
  generalize hr : SourceRounding.floorSqrt q p = r at hlo hhi he0 he1 ⊢
  have hr0 : 0≤r := by rw [← hr]; exact (SourceRounding.floorSqrt_bounds q p hq0).1
  -- error ≤ 3 d with d = 2^-p ≤ 2^-2048 w
  have h350 : power 350≤power 350*2 := by have := power_pos 350; grind
  have hr1 : r≤1 := by
    apply Classical.byContradiction
    intro hn
    have hn' : 1≤r := by grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hn' (power_nonneg 350)
    have h4 := power_one_le 350
    rw [Rat.one_mul] at h3
    grind
  generalize hd : (2:Rat)^p = P at he1
  have hP : 0<P := by rw [← hd]; exact Rat.pow_pos (by decide)
  have hPone : 1≤P := by rw [← hd]; exact power_one_le p
  have hd0 : 0<1/P := inverse_positive P hP
  have hd1 : 1/P≤1 := by
    have h := positive_inverse_bound P 1 (by decide) hPone
    unfold Bounded at h; grind
  have e1 : 2*r/P=2*(r*(1/P)) := by simp only [Rat.div_def]; grind
  have e2 : 1/(P*P)=(1/P)*(1/P) := by simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  have hrd : r*(1/P)≤1/P := by
    have := Rat.mul_le_mul_of_nonneg_right hr1 (Rat.le_of_lt hd0); grind
  have hdd : (1/P)*(1/P)≤1/P := by
    have := Rat.mul_le_mul_of_nonneg_left hd1 (Rat.le_of_lt hd0); grind
  have herr : q-r*r<3*(1/P) := by rw [e1, e2] at he1; grind
  have hpT : power 2048*(T:Rat)≤P := by
    rw [← hd]
    change power 2048*(T:Rat)≤power p
    rw [← hp, power_add]
    have h8 := two_pow_bitLength_ge T
    have h8q : (T:Rat)≤power (8*bitLength T) := by
      unfold power; exact_mod_cast h8
    exact Rat.mul_le_mul_of_nonneg_left h8q (power_nonneg 2048)
  have hdw : 1/P≤(1/power 2048)*w := by
    have hpos : 0<power 2048*(T:Rat) := Rat.mul_pos (power_pos 2048) (by grind)
    have h := positive_inverse_bound P (power 2048*(T:Rat)) hpos hpT
    have : 1/(power 2048*(T:Rat))=(1/power 2048)*w := by
      rw [← hw]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; grind
    unfold Bounded at h
    rw [← this]; exact h.2
  refine ⟨he0,?_⟩
  have h3 := Rat.mul_le_mul_of_nonneg_left hdw (show (0:Rat)≤3 by decide)
  have h := Rat.le_trans (Rat.le_of_lt herr) h3
  simpa only [Rat.div_def,Rat.one_mul,Rat.mul_assoc] using h

theorem baseline_square_error (i T : Nat) (hT : 1≤T) :
    let q := baselineFactor i*desired i T
    let b := baselineRelief i T
    0≤q-b*b ∧ q-b*b≤(3/power 2048)*(1/(T:Rat)) := by
  obtain ⟨hk,hu,hl,_⟩ := baselineK_facts i
  simpa only [baselineRelief,baselinePrecision,selection_q] using
    baseline_square_aux (baselineK i) (baselineLoad i) T hk hT hu hl

#print axioms baseline_square_error
end ConvexUnfolding.SectionK.ReliefPackets
