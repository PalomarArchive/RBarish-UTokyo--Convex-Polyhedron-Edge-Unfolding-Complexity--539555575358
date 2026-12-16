module
public import ConvexUnfolding.Nets.TheoremT.SourceRadialAxis
public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Moving source-corner tests in the checker frame

A certificate can be proved with the literal source labels. Both the
reference corners and the actual first-order field then transform under
one rigid motion, including the final orientation permutation.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.SourcePairs
noncomputable section

theorem source_axis_record (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g≤2*srcN x) :
    let N := srcN x
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let fi := Labels.faceInTree x M
    let fan := FwdB2.FanT m M (fi f) (fi g)
    let I := Labels.recordInput x M
    (∀ (o : SectionD.BinarySourceAssembly.Output) (s t : Triangle Rat) (ord : Nat → Order)
      (U : Nat → Fin 3 → Point Rat), Con.reference coeffHeight x=some o →
      (∀ h, h≤2*N → ∀ k : Fin 3, Labels.recordLabel x M (fi h) ((ord h).index k)=SourceFlat.label N h k) →
      FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) U →
      let F := sourceFrameField s t x M ord U
      FieldStrain (2*N+1) (SourceFlat.face N (refP o)) (fun h k => refH o (SourceFlat.label N h k)) 0 F →
      fan ∨ CornerAxis (sideGap x) (rowGap x) (SourceFlat.face N (refP o) f)
        (SourceFlat.face N (refP o) g) (F f) (F g)) →
    fan ∨ FwdB.CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) := by
  intro N m M fi fan I test
  obtain ⟨o,q,U,href,hq,hU,rfl,rfl⟩ := hbound
  obtain ⟨_,hpatch,_⟩ := forward_mask_parts x src e σ β hfwd
  have hr := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  obtain ⟨ord,hord,hplace⟩ := source_patch_placement x src hfwd.1 M hr o href q hq hpatch
  let s := SourceFlat.face N (refP o) 0
  let t := permute (ord 0) (q (fi 0))
  let a := fun i => Labels.composeOrder (signedOrder q (fi i)) (ord i)
  let F := sourceFrameField s t x M ord U
  have hs : Nondegenerate s := Rat.ne_of_gt (SourceFlat.reference_source_positive _ x src hfwd.1 o href 0 (by omega))
  have hg' : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hfwd.1 M hr o q hq ord hord 0 (by omega))
  have strain := source_order_field_strain x src hfwd.1 M hr o q U hU.2 ord hord s t hplace
  rcases test o s t ord U href hord hU.1 strain with h|h
  · exact Or.inl h
  · right
    have hpos (i : Nat) (hi : i≤2*N) (k : Fin 3) :
        corner (CP.pX (FwdB2.sgnP q) q (fi i)) ((a i).index k)=
        normalize s t (corner (SourceFlat.face N (refP o) i) k) := by
      have h : permute (ord i) (q (fi i))=mapTriangle (normalize s t) (SourceFlat.face N (refP o) i) := hplace i hi
      simp only [a,Labels.composeOrder_index,signedOrder_index,ordered_corner,←corner_permute,h,corner_map]
    have hfield (i : Nat) (k : Fin 3) : pullVector s t ((CP.pV (FwdB2.sgnP q) U) (fi i) ((a i).index k))=F i k := by
      simp only [a,Labels.composeOrder_index,signedOrder_index,CP.pV,sgn_index_inverse]; rfl
    exact corner_axis_cert s t hs hg' _ _ _ _ _ _ h _ _ (fi f) (fi g) (a f) (a g)
      (hpos f hf) (hpos g hg) (hfield f) (hfield g)

#print axioms source_axis_record
end
end ConvexUnfolding.SectionK.SourceSpokes
