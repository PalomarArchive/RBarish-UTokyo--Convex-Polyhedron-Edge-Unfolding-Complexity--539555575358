module
public import ConvexUnfolding.Nets.TheoremT.MixedActualRootView
public import ConvexUnfolding.Nets.TheoremT.MixedRequiredHinges
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The required tree hinges at both upper baseline faces identify their root
with the actual source port's root in the literal common frame.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionK.SourcePairs
noncomputable section

theorem upper_baseline_roots {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ) :
    corner (v.Y (137+(2*srcN x+1))) 0=corner (v.Y 0) 1 ∧
    corner (v.Y (143+(2*srcN x+1))) 1=corner (v.Y 1) 0 := by
  let M := FwdC.fwd (Labels.mesh x) x e σ β
  have hr := required_root_fields x src e σ β hf (fun a k => corner (v.Bod a) k) v.ordE v.eorder
    (fun i hi hb => (v.body.1 i hi hb).2)
  have ports := body_port_endpoints x src e σ β hf v.Bod v.ordS v.ordE v.body v.sorder v.eorder
  have left := (ports 2 (by decide)).2
  have right := (ports 1 (by decide)).1
  rw [show portFace (srcN x) 2=0 by rfl,show SourcePhase.bridgeFace 2=286 by decide +kernel] at left
  rw [show portFace (srcN x) 1=1 by rfl,show SourcePhase.bridgeFace 1=281 by decide +kernel] at right
  have hN := Val.srcN_pos x src hf.1
  simp only [RootView.Y,literal_body_corner,rawOrder,
    if_neg (show ¬137+(2*srcN x+1)≤2*srcN x by omega),if_neg (show ¬143+(2*srcN x+1)≤2*srcN x by omega),
    if_pos (Nat.zero_le _),if_pos (show 1≤2*srcN x by omega),Nat.add_sub_cancel]
  exact ⟨congrArg (inversePoint v.s v.t) (hr.1.trans left.symm),
    congrArg (inversePoint v.s v.t) (hr.2.trans right.symm)⟩

#print axioms upper_baseline_roots
end
end ConvexUnfolding.SectionK.MixedFaces
