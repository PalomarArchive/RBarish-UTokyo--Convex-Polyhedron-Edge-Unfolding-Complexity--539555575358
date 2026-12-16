module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseTransfer
public import ConvexUnfolding.Nets.Tables.ReliefPacketRootGrid

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transport of a uniform slope error along a decoded path
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.HGT (strain)
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

theorem retained_step_named (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (h : Nat × Nat × Nat × Nat) (hm : h∈selectedHinges N e (layoutOf P N e)) :
    let L := layoutOf P N e
    let A := lP P N L h.2.2.1
    let G := capG P H N L
    let K := nominalPair P H nu O N e
    (K h.2.1).1=(K h.1).1-det2 (G h.1) (G h.2.1)/2 ∧
    (K h.2.1).2=add2 (K h.1).2 (shiftIncrement (G h.1) (G h.2.1) A) := by
  intro L A G K
  have hFaces := selectedHinges_faces N e L
  obtain ⟨hf,hg⟩ := hFaces h hm
  obtain ⟨⟨a,b,ha,hb,hab,ha',hb'⟩,⟨c,d,hc,hd',_,hc',hd''⟩⟩ := hinge_corners P N e hd h hm
  let B := lP P N L h.2.2.2
  have hne := corner_dot_ne (lP P N L) (lface L h.1) (layout_det_ne P N e hP hd h.1 hf) a b ha hb hab

  have compat := HGT.hinge_compatible (lP P N L) (lH H N L) (lface L h.1) (lface L h.2.1)
    (layout_det_ne P N e hP hd h.1 hf) (layout_det_ne P N e hP hd h.2.1 hg) a b c d ha hb hc hd'
    (ha'.trans hc'.symm) (hb'.trans hd''.symm)
  change dot2 (sub2 (G h.1) (G h.2.1)) (sub2 (lP P N L (HGT.corner (lface L h.1) b))
    (lP P N L (HGT.corner (lface L h.1) a)))=0 at compat
  rw [ha',hb'] at compat hne
  have bound := fieldOf_hinge P H nu O N e hP hd h hm (fieldWith_isSome _ _ _ _ _
    (decoded_selector_coverage P H N hN e hd h.1 hf))
  exact coefficient_step _ _ _ _ A B compat hne bound.1 bound.2

#print axioms retained_step_named
end ConvexUnfolding.SectionK.ReliefPackets
