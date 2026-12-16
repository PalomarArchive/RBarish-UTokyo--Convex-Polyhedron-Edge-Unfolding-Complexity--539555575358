module
public import ConvexUnfolding.Nets.Tables.ReliefBaseReflections
public import ConvexUnfolding.Nets.Tables.ReliefPacketBinary
public import ConvexUnfolding.Nets.Heights.RefDen

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The coefficient height of every preliminary decoded state

A single height-denominator factor depends on the input. Squaring the
face gradients uses it twice, so the input bit length has coefficient 18.
The final rational row fits the inherited affine height bound.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid

private theorem two_mul_power (m : Nat) : 2*2^m=2^(1+m) := by rw [Nat.pow_add]

theorem constant_height (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (e : W) (hd : decode (srcN x) e=true)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    Height (20*bitLength (srcT x)+131072)
      (rowValue (refP o) (heightsAt (refH o) reliefZero) nuC circumC (srcN x) e f g r) := by
  obtain ⟨D,hD,hDp,hDiv⟩ := refHeightDenominators x src hx o ho
  let N := srcN x
  let T := bitLength (srcT x)
  let P := refP o
  let H := heightsAt (refH o) reliefZero
  let G := phaseDen*((D*templateDetDen)*rimMultiplier)
  let M : Rat := 2^172
  let d := latticeNat*((2*G*G)*latticeNat)
  have hp := phase_sizes
  have hdet := templateDetDen_bits
  have hrim : 0<rimMultiplier ∧ rimMultiplier<2^242 := by decide +kernel
  have hP := footprintVtab x src hx o ho
  have hN := Val.srcN_pos x src hx
  have hh (v : Nat) (hv : v<901) (hb : oldLabel v=true) : ScalarBox (D:Rat) 2 (refH o (sh N v)) := by
    have hs : oldLabel (sh N v)=true := by
      unfold oldLabel at hb ⊢
      simp only [decide_eq_true_eq] at hb ⊢
      unfold sh SectionC.FixedGuardConstruction.sourceShift
      split <;> omega
    exact scalarBox_of_den (hDiv _ (notSrc_shift _ _) (not_born _ hs)) (preliminary_height_box x src hx o ho v hv)
  have hg (q : Nat) (hq : q<1797) : VectorBox (G:Rat) M (capG P H N (layoutOf P N e) q) := by
    obtain ⟨j,hj⟩ := actual_chart_gradient P H N e hP hd q hq
    rw [hj]
    have h := rotation_box j ((D:Rat)*templateDetDen) (2^171) _ (template_gradient_bound D (refH o) N hh q hq)
    simp only [G,Rat.natCast_mul]
    exact ⟨(h.1.multiple phaseDen).mono (by decide +kernel),(h.2.multiple phaseDen).mono (by decide +kernel)⟩
  have hroot := bridge_box P H N hN e hP hd G M (by decide +kernel) (Nat.dvd_mul_right _ _) hg
  have hb := emitted_row_box P H nuC circumC N hN e hP hd G M hg hroot f g r hr
  have hGp : 0<G := Nat.mul_pos hp.1 (Nat.mul_pos (Nat.mul_pos hD hdet.1) hrim.1)
  have hdp : 0<d := Nat.mul_pos hp.2.2.1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide +kernel) hGp) hGp) hp.2.2.1)
  have hGmax : G≤2^(9*T+40000) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hp.2.1)
      (Nat.mul_le_mul (Nat.mul_le_mul hDp (Nat.le_of_lt hdet.2)) (Nat.le_of_lt hrim.2)))
    simp only [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide +kernel)
    dsimp [T]
    omega
  have hmax : d≤2^(18*T+82000) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hp.2.2.2)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hGmax) hGmax) (Nat.le_of_lt hp.2.2.2)))
    rw [two_mul_power]
    simp only [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide +kernel)
    omega
  have hnum : 2^367*d≤2^(20*T+131072) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hmax)
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide +kernel)
    omega
  have hden : d≤2^(20*T+131072) := Nat.le_trans hmax (Nat.pow_le_pow_right (by decide +kernel) (by omega))
  apply box_height (D:=d) (M:=2^367) hdp hden hnum
  have he : (d:Rat)=latticeDen*((2*(G:Rat)*G)*latticeDen) := by
    simp only [d,Rat.natCast_mul,Rat.natCast_ofNat,lattice_cast]
  rw [he]
  exact hb.mono (by decide +kernel)

theorem stateRowBound_valid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    StateRowBound x := by
  intro o ho e _ hd row hm
  simp only [stateRows] at hm
  split at hm
  · cases hm
  · obtain ⟨t,ht,hrow⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,ha,rfl⟩ := List.mem_map.mp hrow
    have hr : IsRow (refP o) (srcN x) e t.1 t.2.1 r := ⟨t,ht,rfl,rfl,ha⟩
    exact ⟨constant_height x src hx o ho e hd t.1 t.2.1 r hr,
      pure_coefficient_height _ _ _ (Val.srcN_pos x src hx) e (footprintVtab x src hx o ho) hd t.1 t.2.1 r hr⟩

#print axioms stateRowBound_valid
end ConvexUnfolding.SectionK.ReliefPackets
