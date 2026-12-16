module
public import ConvexUnfolding.Nets.Tables.ReliefPacketHingeBound
public import ConvexUnfolding.Nets.Tables.ReliefPacketPath
public import ConvexUnfolding.Nets.Tables.ReliefPacketForest
public import ConvexUnfolding.Nets.TheoremT.ExteriorSideGap
public import ConvexUnfolding.Nets.TheoremT.SourceGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A uniform bound on the actual nominal selector for every decoded state

The three nominal component roots and all 1,797 possible face gradients
control every selected coefficient. The bound on denominator size does
not grow with distance in the tree.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

def nominalPair (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : W) (q : Nat) :=
  (fieldOf P H nu O N e q).getD (0,(0,0))

def PairBound (D M : Rat) (n : Nat) (k : Rat × Q2) : Prop :=
  ScalarBox (2*D*D) ((n:Rat)*(M*M)) k.1 ∧
    VectorBox ((2*D*D)*latticeDen) ((n:Rat)*(3*M*M*8)) k.2

theorem nominal_corner_box (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (q : Nat) (hq : q<1797) (k : Fin 3) : VectorBox latticeDen 8 (tableCorner P N e q k) := by
  obtain ⟨i,j,hi,hj⟩ := table_corner_grid P N e hP q hq k
  have hb := layout_corner_box P N e hP q hq k
  exact ⟨⟨⟨i,hi⟩,hb.1⟩,⟨⟨j,hj⟩,hb.2⟩⟩

theorem nominal_pair_bound (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (D M : Rat) (hG : ∀ q, q<1797 → VectorBox D M (capG P H N (layoutOf P N e) q))
    (hroot : ∀ i, i<3 → PairBound D M 1 (nominalPair P H nu O N e (bridgeFace i)))
    (q : Nat) (hq : q<1797) : PairBound D M 1797 (nominalPair P H nu O N e q) := by
  let L := layoutOf P N e
  let K := nominalPair P H nu O N e
  let G := capG P H N L
  obtain ⟨i,hi,hpath⟩ := decoded_model_reach P N hN e hd q hq
  have hM2 : 0≤M*M := qsq_nonneg M
  have hM3 : 0≤3*M*M*8 := by grind
  have hFaces := selectedHinges_faces N e L
  apply finite_reach_bound 1797 (bridgeFace i) q (ModelAdj P N e) (fun n f => PairBound D M n (K f))
    (Nat.lt_trans (port_faces_upper i hi) (by decide)) _ (hroot i hi) _ _ hpath
  · intro f g h
    obtain ⟨h,hm,hj⟩ := h
    obtain ⟨hf,hg⟩ := hFaces h hm
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  · intro k l f hkl hf
    have e1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hkl) hM2
    have e2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hkl) hM3
    exact ⟨hf.1.mono e1,hf.2.1.mono e2,hf.2.2.mono e2⟩
  · intro n f g hk he
    obtain ⟨h,hm,hor⟩ := he
    obtain ⟨hf,hg⟩ := hFaces h hm
    obtain ⟨⟨a,b,ha,hb,hab,ha',hb'⟩,⟨c,d,hc,hd',_,hc',hd''⟩⟩ := hinge_corners P N e hd h hm
    let A := lP P N L h.2.2.1
    let B := lP P N L h.2.2.2
    have hA : VectorBox latticeDen 8 A := by
      have hp := nominal_corner_box P N e hP h.1 hf ⟨a,ha⟩
      change VectorBox latticeDen 8 (lP P N L (HGT.corner (lface L h.1) a)) at hp
      rwa [ha'] at hp
    have hne := corner_dot_ne (lP P N L) (lface L h.1) (layout_det_ne P N e hP hd h.1 hf) a b ha hb hab
    have compat := HGT.hinge_compatible (lP P N L) (lH H N L) (lface L h.1) (lface L h.2.1)
      (layout_det_ne P N e hP hd h.1 hf) (layout_det_ne P N e hP hd h.2.1 hg) a b c d ha hb hc hd'
      (ha'.trans hc'.symm) (hb'.trans hd''.symm)
    change dot2 (sub2 (G h.1) (G h.2.1)) (sub2 (lP P N L (HGT.corner (lface L h.1) b))
      (lP P N L (HGT.corner (lface L h.1) a)))=0 at compat
    rw [ha',hb'] at compat hne
    have bound := fieldOf_hinge P H nu O N e hP hd h hm (fieldWith_isSome _ _ _ _ _
      (decoded_selector_coverage P H N hN e hd h.1 hf))
    rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact coefficient_step_bound D latticeDen M 8 _ _ A _ _ (hG _ hf) (hG _ hg) hA
        (coefficient_step _ _ _ _ A B compat hne bound.1 bound.2) n hk.1 hk.2
    · have rev : dot2 (sub2 (G h.2.1) (G h.1)) (sub2 B A)=0 := by
        change dot2 (sub2 (G h.1) (G h.2.1)) (sub2 B A)=0 at compat
        simp only [dot2,sub2] at compat ⊢
        grind
      exact coefficient_step_bound D latticeDen M 8 _ _ A _ _ (hG _ hg) (hG _ hf) hA
        (coefficient_step _ _ _ _ A B rev hne bound.1.symm bound.2.symm) n hk.1 hk.2

#print axioms nominal_pair_bound
end ConvexUnfolding.SectionK.ReliefPackets
