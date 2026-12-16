module

public import ConvexUnfolding.Nets.Tables.BeforeD2RootUpperPlacement
public import ConvexUnfolding.Nets.Unfoldings.SourceTreeField
public import ConvexUnfolding.Nets.Unfoldings.SourceFrameData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual upper edge strain at the literal reference labels

Fixing the source root triangle makes its normalization the identity on the whole plane. The actual upper triangle corners and the velocities indexed by original vertex labels then satisfy the exact edge equation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

/-- A nondegenerate triangle determines its own coordinate frame pointwise. -/
theorem normalize_same_triangle (s : Triangle Rat) (hs : orient s.a s.b s.c ≠ 0)
    (p : Point Rat) : normalize s s p = p := by
  have hg : RootGram s s := ⟨rfl,rfl,rfl⟩
  have hr := barycentric_reconstruction s p hs
  calc
    normalize s s p = normalize s s
        (combination s (orient s.b s.c p / orient s.a s.b s.c)
          (orient s.c s.a p / orient s.a s.b s.c) (orient s.a s.b p / orient s.a s.b s.c)) :=
      congrArg (normalize s s) hr
    _ = p := by
      rw [normalize_combination _ _ _ _ _ _ (barycentric_sum s p hs), normalize_root s s hs hg]
      exact hr.symm

theorem upper_corner_beforeD2 (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ExteriorOrderLabels x mask ordE)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : DecodeBeforeD2 (srcN x) e)
    (h0 : permute (ordS 0) (q (Labels.faceInTree x mask 0)) =
      SourceFlat.face (srcN x) (refP o) 0) (f : Nat) (hf : f<561) (k : Fin 3) :
    corner (q (exteriorTreeFace x mask f)) ((ordE f).index k)=
      refP o (Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k) := by
  have h := congrArg (fun t : Triangle Rat => corner t k)
    (upper_placement_beforeD2 x src hx mask hr o href q hq hpatch ordS ordE hS hE e he hd f hf)
  rw [h0,corner_permute,corner_map,normalize_same_triangle _ (Rat.ne_of_gt
      (SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega))),
    upper_nominal_corner _ _ _ _ hf] at h
  exact h

theorem upper_literal_strain_beforeD2 (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ExteriorOrderLabels x mask ordE)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : DecodeBeforeD2 (srcN x) e)
    (h0 : permute (ordS 0) (q (Labels.faceInTree x mask 0)) =
      SourceFlat.face (srcN x) (refP o) 0)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain (Labels.recordInput x mask).length q (Labels.recordHeight x o mask) 0 U)
    (f : Nat) (hf : f<561) (a b : Fin 3) :
    let t := (extFaces (srcN x)).getD f (0,0,0)
    let i := exteriorTreeFace x mask f
    let u := Labels.labelAt t a
    let v := Labels.labelAt t b
    2*dot (sub (refP o v) (refP o u))
      (sub (treeVertexField x mask U i v) (treeVertexField x mask U i u)) =
        (refH o v-refH o u)*(refH o v-refH o u) := by
  intro t i u v
  have hft := exterior_tree_lt x src hx mask hr f (by omega)
  have hvalue : ∀ k : Fin 3, treeVertexField x mask U i (Labels.labelAt t k) =
      U i ((ordE f).index k) := by
    intro k
    unfold treeVertexField
    rw [← hE f (by omega) k]
    exact SectionI.Fib.CT.uOf_corner (Labels.recordLabel x mask) U i
      (Labels.record_labels_distinct x src hx mask hr i hft) _
  have hheight : ∀ k : Fin 3, Labels.recordHeight x o mask i ((ordE f).index k)=
      refH o (Labels.labelAt t k) := by
    intro k
    exact congrArg (refH o) (hE f (by omega) k)
  have hs := hU i hft ((ordE f).index a) ((ordE f).index b)
  have ha := upper_corner_beforeD2 x src hx mask hr o href q hq hpatch ordS ordE hS hE e he hd h0 f hf a
  have hb := upper_corner_beforeD2 x src hx mask hr o href q hq hpatch ordS ordE hS hE e he hd h0 f hf b
  change corner (q i) ((ordE f).index a)=refP o (Labels.labelAt t a) at ha
  change corner (q i) ((ordE f).index b)=refP o (Labels.labelAt t b) at hb
  change 2*dot (sub (refP o (Labels.labelAt t b)) (refP o (Labels.labelAt t a)))
    (sub (treeVertexField x mask U i (Labels.labelAt t b)) (treeVertexField x mask U i (Labels.labelAt t a)))=_
  rw [hvalue a,hvalue b]
  simp only [ha,hb,hheight,Rat.zero_mul,Rat.add_zero] at hs
  exact hs

end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase

#print axioms ConvexUnfolding.SectionJ.TheoremT.SourcePhase.upper_corner_beforeD2
#print axioms ConvexUnfolding.SectionJ.TheoremT.SourcePhase.upper_literal_strain_beforeD2
