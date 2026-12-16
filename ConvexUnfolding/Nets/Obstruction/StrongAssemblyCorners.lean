module
public import ConvexUnfolding.Nets.Obstruction.StrongViewSelected
public import ConvexUnfolding.Nets.Obstruction.StrongRecordCorner

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A closed contact at an actual assembly corner forces its full-mesh mark

X2⁺ checks the face pair inside the matching assembly view. Restricting an
opposite-sided full unfolding produces an opposite-sided view unfolding.
The successful weak view check supplies its pairwise disjointness, so the
view's strong contact test applies before global acceptance is known.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Strong.ClosedContact ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.AssemblyView
noncomputable section

theorem same_assembly_corner_mark (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.strongExterior x e=true)
    (Bod : Nat → Triangle Rat) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let r := traversal m M
    Unfolding (Labels.recordInput x M) Bod → ∀ i j, i<CT.trF m M → j<CT.trF m M → i≠j →
      PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) → ∀ k : Fin 3,
      Closed (Bod j) (corner (Bod i) k) →
      meshGlueB m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) ((visitAt r i).order.index k).val=true := by
  intro m M r unfoldB i j hi hj hij same k contact
  have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  obtain ⟨l,hl,d,hdl,hf,hg⟩ := same
  obtain ⟨bounds,vmatch⟩ := forward_view_before_check x src e σ β hfwd l hl d hdl
  exact record_corner_mark m M (Labels.mesh_valid x src hfwd.1) route d.1 d.2 bounds vmatch
    (view_selected_strong x src hfwd.1 e he l hl d hdl) Bod unfoldB i j hi hj hij hf hg k contact

#print axioms same_assembly_corner_mark
end
end ConvexUnfolding.SectionK.MixedFaces
