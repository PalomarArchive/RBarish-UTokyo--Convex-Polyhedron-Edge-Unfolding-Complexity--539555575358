module
public import ConvexUnfolding.Nets.Tables.ReliefPacketRootGrid
public import ConvexUnfolding.Nets.Tables.ReliefPacketSlopes
public import ConvexUnfolding.Nets.Tables.ReliefPacketCoefficients
public import ConvexUnfolding.Nets.Body.AbsAnnotate
public import ConvexUnfolding.Nets.Heights.RefDen

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The 8,192-bit bound for the actual relief coefficients

The same common denominator bounds every pure-hat field and the flat
field subtracted from it. It includes both occurrences of the stored
coordinate lattice in the signed row determinant.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.RationalHeight

theorem box_height {q : Rat} {D M b : Nat} (hD : 0<D) (hDen : D≤2^b) (hNum : M*D≤2^b)
    (h : ScalarBox (D:Rat) (M:Rat) q) : Height b q := by
  obtain ⟨i,hi⟩ := h.integral
  have hdv := den_dvd_of_int q D i ((Rat.mul_comm _ _).trans hi)
  have hd' := Nat.le_of_dvd hD hdv
  have hm : Con.rabs q≤(M:Rat) := by
    rcases h.magnitude with ⟨hl,hr⟩
    unfold Con.rabs
    split <;> grind
  rw [Con.rabs_eq_natAbs_div] at hm
  have hnum' := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (Rat.natCast_pos.mpr q.den_pos))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos))] at hnum'
  have hn : q.num.natAbs≤M*q.den := by exact_mod_cast hnum'
  exact ⟨Nat.le_trans hn (Nat.le_trans (Nat.mul_le_mul_left M hd') hNum),Nat.le_trans hd' hDen⟩

theorem pure_coefficient_height (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (a : Rat)
    (ha : a∈(compileRow P H nuC circumC N e f g r).coefficients) : Height 8192 a := by
  obtain ⟨j,hj,rfl⟩ := coefficient_is_pure P H N hN e hP hd nuC circumC f g r hr a ha
  let D := phaseDen*seedDen j
  let M : Rat := 2^168
  let d := latticeNat*((2*D*D)*latticeNat)
  have hp := phase_sizes
  have hs := (seed_grid j hj).1
  have hdiv : phaseDen∣D := Nat.dvd_mul_right _ _
  have hg (q : Nat) (hq : q<1797) :
      VectorBox (D:Rat) M (capG P (reliefResponse j) N (layoutOf P N e) q) := by
    have h := unit_gradient_bound P N e hP j hj q hq
    rw [show (D:Rat)=(phaseDen:Rat)*(seedDen j:Rat) by exact Rat.natCast_mul _ _]
    exact ⟨(scalarBox_of_den h.1.1 h.2.1).multiple phaseDen,
      (scalarBox_of_den h.1.2 h.2.2).multiple phaseDen⟩
  have hzero (q : Nat) (_ : q<1797) :
      VectorBox (D:Rat) M (capG P reliefZero N (layoutOf P N e) q) := by
    have hz : capG P reliefZero N (layoutOf P N e) q=(0,0) := Ext.gradient_zero _ _ _ rfl rfl rfl
    rw [hz]
    exact ⟨ScalarBox.zero _ _ (by decide +kernel),ScalarBox.zero _ _ (by decide +kernel)⟩
  have hu := emitted_row_box P (reliefResponse j) nuC circumC N hN e hP hd D M hg
    (bridge_box P _ N hN e hP hd D M (by decide +kernel) hdiv hg) f g r hr
  have hz := emitted_row_box P reliefZero nuC circumC N hN e hP hd D M hzero
    (bridge_box P _ N hN e hP hd D M (by decide +kernel) hdiv hzero) f g r hr
  have hb := hu.sub hz
  have hnp : 0<d := Nat.mul_pos hp.2.2.1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide +kernel)
    (Nat.mul_pos hp.1 hs.1)) (Nat.mul_pos hp.1 hs.1)) hp.2.2.1)
  have hDp : D≤2^2170 := by
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hp.2.1) (Nat.le_of_lt hs.2)) (by decide +kernel)
  have hmax : d≤2^5921 := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hp.2.2.2)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hDp) hDp) (Nat.le_of_lt hp.2.2.2)))
    decide +kernel
  apply box_height (D:=d) (M:=2^360) hnp (Nat.le_trans hmax (by decide +kernel))
    (Nat.le_trans (Nat.mul_le_mul_left _ hmax) (by decide +kernel))
  have he : (d:Rat)=latticeDen*((2*(D:Rat)*D)*latticeDen) := by
    simp only [d,Rat.natCast_mul,Rat.natCast_ofNat,lattice_cast]
  rw [he]
  exact hb.mono (by decide +kernel)

#print axioms pure_coefficient_height
end ConvexUnfolding.SectionK.ReliefPackets
