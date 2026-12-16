module
public import ConvexUnfolding.Nets.Obstruction.StrongAssemblyCorners
public import ConvexUnfolding.Nets.TheoremT.MixedActualRootView

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The full-mesh corner mark in the literal mixed root view
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.MaskAdapter
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionK.SourcePairs
noncomputable section

theorem root_view_corner_mark (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.strongExterior x e=true)
    (X : Nat → Triangle Rat) (C Γ : Rat) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let r := traversal m M
    let id := Labels.faceInTree x M
    ∀ v : RootView x e M X C Γ, ∀ f g, f<nFaces (srcN x) → g<nFaces (srcN x) → f≠g →
      PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m M (id f)) (FwdB2.mfOf m M (id g)) → ∀ k : Fin 3,
      Closed (v.Y g) (corner (v.Y f) k) →
      MeshGlue.meshGlueB m M (FwdB2.mfOf m M (id f)) (FwdB2.mfOf m M (id g))
        ((visitAt r (id f)).order.index (((rawOrder (srcN x) v.ordS v.ordE) f).index k)).val=true := by
  intro m M r id v f g hf hg hfg same k hc
  let O := rawOrder (srcN x) v.ordS v.ordE
  let P := inversePoint v.s v.t
  have lin : PreservesCombinations P := fun q a b c h => (carry_inversePoint v.s v.t q (a,b,c) h).symm
  have point : corner (v.Y f) k=P (corner (v.Bod (id f)) ((O f).index k)) := literal_body_corner ..
  have cl : Closed (mapTriangle P (v.Bod (id g))) (corner (v.Y f) k) :=
    (Restrict.closed_permute (O g) _ _).mp hc
  obtain ⟨z,hz,eq⟩ := (ClosedContact.closed_map P lin _ _).mp cl
  rw [point] at eq
  have ez := pull_injective v.s v.t v.nondeg v.gram _ _ eq
  have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  exact same_assembly_corner_mark x src e σ β hfwd he v.Bod v.body (id f) (id g)
    (full_face_tree_lt x src hfwd.1 M route f hf) (full_face_tree_lt x src hfwd.1 M route g hg)
    (fun h => hfg (full_face_tree_injective x src hfwd.1 M route f g hf hg h)) same ((O f).index k) (ez ▸ hz)

#print axioms root_view_corner_mark
end
end ConvexUnfolding.SectionK.MixedFaces
