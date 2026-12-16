module
public import ConvexUnfolding.Nets.Obstruction.PhysicalPairCoverage
public import ConvexUnfolding.Nets.TheoremT.MixedRootLabels
public import ConvexUnfolding.Nets.TheoremT.ReferenceFaces
public import ConvexUnfolding.Nets.Fibers.ForwardUa
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The two physical pair obligations on original face labels
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.Reduction.Geometry ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.SharedCoverage
open ConvexUnfolding.SectionK.MixedFaces
noncomputable section

def FaceBranch (x : W) (src : BinarySource.Source) (e σ β : W) (X Lay : Fib.RLayout) (V : Fib.RField)
    (C Γ : Rat) (Test : Prop) : Prop :=
  Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ →
    BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ → C<sideGap x → Γ<rowGap x → Test

def SharedRootRows : Prop :=
  ∀ x src e σ β X Lay V C Γ, FaceBranch x src e σ β X Lay V C Γ <|
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    ∀ f g, f≤2*srcN x → g<1797 → ¬NoCommonRoot (srcN x) f g →
      let i := Labels.faceInTree x M f
      let j := exteriorTreeFace x M g
      ¬Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) →
      Strong.PairClasses.Unglued m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) →
      PaidPair x e m M X Lay V i j

def ExteriorCrossRows : Prop :=
  ∀ x src e σ β X Lay V C Γ, FaceBranch x src e σ β X Lay V C Γ <|
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    ∀ f g, f<1797 → g<1797 → f≠g → Ext.inBOf (srcN x) e f≠Ext.inBOf (srcN x) e g →
      Ext.x1 Ext.coeffHeight x e=true → PaidPair x e m M X Lay V (exteriorTreeFace x M f) (exteriorTreeFace x M g)

end
end ConvexUnfolding.SectionK.FacePairs
