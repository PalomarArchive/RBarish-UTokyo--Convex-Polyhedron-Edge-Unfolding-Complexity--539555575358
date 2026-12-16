module
public import ConvexUnfolding.Nets.TheoremT.ExteriorPortFields
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeActual

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw body corners on the ports and the restored upper source seam
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.SourceSpokes

private def unitFrame : Triangle Rat := ⟨(0,0),(1,0),(0,1)⟩

private theorem unit_pull (v : Point Rat) : pullVector unitFrame unitFrame v=v := by
  have one : linearNormalize unitFrame unitFrame (1,0)=(1,0) := by decide +kernel
  have two : linearNormalize unitFrame unitFrame (0,1)=(0,1) := by decide +kernel
  unfold pullVector
  rw [one,two]
  apply Prod.ext <;> simp only [dot] <;> grind

theorem body_glued {I : DeterministicTreeChecker.Input} {Bod : Nat → Triangle Rat}
    (h : Unfolding I Bod) : FieldGlued I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) (fun i k => corner (Bod i) k) :=
  fun i hi hlt => (h.1 i hi hlt).2

theorem body_port_endpoints (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (Bod : Nat → Triangle Rat)
    (ordS ordE : Nat → Order) :
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let fi := Labels.faceInTree x M
    Unfolding I Bod →
    (∀ f, f≤2*srcN x → ∀ k : Fin 3, Labels.recordLabel x M (fi f) ((ordS f).index k)=SourceFlat.label (srcN x) f k) →
    ExteriorOrderLabels x M ordE → ∀ c, c<3 →
      let f := portFace (srcN x) c
      let g := bridgeFace c
      corner (Bod (fi f)) ((ordS f).index 0)=corner (Bod (exteriorTreeFace x M g)) ((ordE g).index 0) ∧
      corner (Bod (fi f)) ((ordS f).index 1)=corner (Bod (exteriorTreeFace x M g)) ((ordE g).index 2) := by
  intro M I fi hB hS hE c hc
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have glued := retained_field x src hf.1 M route _ (body_glued hB) ordS ordE hS hE e
    (forward_mask_parts x src e σ β hf).1 hf.2.1 unitFrame unitFrame c hc
  simpa only [sourceFrameField,exteriorFrameField,unit_pull] using glued

private theorem first_rung (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) :
    (FwdC.fwd (Labels.mesh x) x e σ β).getD (srcPos (srcN x) 0) false=true := by
  let N := srcN x
  let M := FwdC.fwd (Labels.mesh x) x e σ β
  obtain ⟨ss,hlen,hN,hmask⟩ := actual_forward_word x src e σ β hf
  have hn : 0<srcN x := Val.srcN_pos x src hf.1
  have first : bit (srcWord ss β) 0=true := by
    cases ss with
    | nil => simp only [List.length_nil,Nat.mul_zero] at hN; omega
    | cons a ss =>
      cases β with
      | nil => simp at hlen
      | cons b bs => cases a <;> rfl
  rw [←hmask,BE.SW,srcPart,bit_ofFn _ _ (show 0<3*srcN x by omega)] at first
  exact first

theorem body_seam_endpoints (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (Bod : Nat → Triangle Rat) (ord : Nat → Order) :
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let N := srcN x
    let fi := Labels.faceInTree x M
    Unfolding (Labels.recordInput x M) Bod →
    (∀ f, f≤2*N → ∀ k : Fin 3, Labels.recordLabel x M (fi f) ((ord f).index k)=SourceFlat.label N f k) →
      corner (Bod (fi 0)) ((ord 0).index 0)=corner (Bod (fi 1)) ((ord 1).index 1) ∧
      corner (Bod (fi 0)) ((ord 0).index 2)=corner (Bod (fi 1)) ((ord 1).index 2) := by
  intro M N fi hB hS
  have hn : 0<N := Val.srcN_pos x src hf.1
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have ends : patchEnds N 0 0=(0,1) := by
    unfold patchEnds top ladderEnds
    simp only [ite_true,Nat.mul_zero,Nat.zero_add,show ¬0=2*N+1 by omega,
      show ¬1=2*N+1 by omega,ite_false]
  have g0 : SectionG.SourcePatchLabels.gen 2 285 N 0=(2,0,285) := SourceFlat.gen_left N 0 hn
  have g1 : SectionG.SourcePatchLabels.gen 2 285 N 1=(1,2,285) := SourceFlat.gen_right N 0 hn
  have hs : SourceFlat.label N 0 0=2 ∧ SourceFlat.label N 0 2=285 ∧
      SourceFlat.label N 1 1=2 ∧ SourceFlat.label N 1 2=285 := by
    simp only [SourceFlat.label,g0,g1]; exact ⟨rfl,rfl,rfl,rfl⟩
  have edges : srcEdge 0=(2,285) := by decide +kernel
  have glued := source_order_field_glue x src hf.1 M route _ (body_glued hB) ord hS unitFrame unitFrame
    0 0 hn (by decide) (first_rung x src e σ β hf) 0 2 1 2
    (by simpa only [show srcN x=N from rfl,ends,edges] using hs.1)
    (by simpa only [show srcN x=N from rfl,ends,edges] using hs.2.1)
    (by simpa only [show srcN x=N from rfl,ends,edges] using hs.2.2.1)
    (by simpa only [show srcN x=N from rfl,ends,edges] using hs.2.2.2)
  simpa only [show srcN x=N from rfl,ends,sourceFrameField,unit_pull] using glued

#print axioms body_port_endpoints
#print axioms body_seam_endpoints
end ConvexUnfolding.SectionK.MixedFaces
