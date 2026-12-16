module
public import ConvexUnfolding.Nets.Obstruction.RootFieldMark
public import ConvexUnfolding.Nets.TheoremT.MixedRootGluing
public import ConvexUnfolding.Nets.TheoremT.MixedRequiredHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The same physical source root persists along every consecutive retained
spoke. At the two upper ports its marked component also contains the
adjacent exterior bridge and the required upper baseline face.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.SourceSpokes
noncomputable section

private def identityFrame : Triangle Rat := ⟨(0,0),(1,0),(0,1)⟩
private theorem identity_pull (v : Point Rat) : pullVector identityFrame identityFrame v=v := by
  have a : linearNormalize identityFrame identityFrame (1,0)=(1,0) := by decide +kernel
  have b : linearNormalize identityFrame identityFrame (0,1)=(0,1) := by decide +kernel
  unfold pullVector; rw [a,b]; apply Prod.ext <;> simp only [dot] <;> grind

theorem retained_root_identified (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M)) (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3, Labels.recordLabel x M (Labels.faceInTree x M f) ((ord f).index k)=SourceFlat.label (srcN x) f k)
    (r a b : Nat) (hroot : r<2) (hab : a≤b) (hb : b≤srcN x) (ka kb : Fin 3)
    (ha : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ka=r)
    (hbv : SourceFlat.label (srcN x) (sideFace (srcN x) r b) kb=r)
    (keep : ∀ j, a≤j → j<b → bit (BE.SW (srcN x) M) (3*j+1+r)=true) :
    let m := Labels.mesh x
    let J := sideFace (srcN x) r
    let fi := Labels.faceInTree x M
    MeshGlue.MeshIdentified m M (MeshGlue.toMesh (traversal m M) (fi (J a),((ord (J a)).index ka).val))
      (MeshGlue.toMesh (traversal m M) (fi (J b),((ord (J b)).index kb).val)) := by
  intro m J fi
  apply identified_of_glued_fields m M hr _ _ _ _
  exact fun U h => retained_root_fields x src hx M hr U h ord hord r a b hroot hab hb ka kb ha hbv keep

theorem port_root_field (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (ordS ordE : Nat → Order) (U : Nat → Fin 3 → Q2) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let fi := Labels.faceInTree x M
    let fe := exteriorTreeFace x M
    (∀ f, f≤2*N → ∀ k : Fin 3, Labels.recordLabel x M (fi f) ((ordS f).index k)=SourceFlat.label N f k) → ExteriorOrderLabels x M ordE →
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) U →
    U (fi 0) ((ordS 0).index 1)=U (fe 286) ((ordE 286).index 2) ∧
    U (fi 1) ((ordS 1).index 0)=U (fe 281) ((ordE 281).index 0) := by
  intro N M I fi fe hs he hu
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have p := retained_field x src hf.1 M route U hu ordS ordE hs he e (forward_mask_parts x src e σ β hf).1 hf.2.1 identityFrame identityFrame
  have a := (p 2 (by decide)).2
  have b := (p 1 (by decide)).1
  simpa only [sourceFrameField,exteriorFrameField,identity_pull,show portFace (srcN x) 2=0 by rfl,
    show portFace (srcN x) 1=1 by rfl,show bridgeFace 2=286 by decide +kernel,show bridgeFace 1=281 by decide +kernel] using And.intro a b

def upperPortBridge (r : Nat) := if r=0 then 286 else 281
def upperBaseline (r : Nat) := if r=0 then 137 else 143

theorem retained_upper_fans (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (r i : Nat) (hr : r<2) (hi : i≤srcN x)
    (keep : let M := FwdC.fwd (Labels.mesh x) x e σ β
      ∀ j, 0≤j → j<i → bit (BE.SW (srcN x) M) (3*j+1+r)=true) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let srcFace := Labels.faceInTree x M (sideFace (srcN x) r i)
    FwdB2.FanT m M srcFace (exteriorTreeFace x M (upperPortBridge r)) ∧
    FwdB2.FanT m M srcFace (exteriorTreeFace x M (upperBaseline r)) := by
  intro m M f
  let N := srcN x
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have hn := Val.srcN_pos x src hf.1
  obtain ⟨ord,hord⟩ := source_record_orders x src hf.1 M route
  obtain ⟨ext,hext⟩ := exterior_record_orders x src hf.1 M route
  obtain ⟨k,hk⟩ := side_root_corner N r i hn hr hi
  let J := sideFace N r
  let p := (ord (J i)).index k
  let k0 : Fin 3 := if r=0 then 1 else 0
  have hJ0 : J 0=r := by simp only [J,sideFace,ite_eq_left (show 0<N from hn),Nat.mul_zero,Nat.zero_add]
  have h0 : SourceFlat.label N (J 0) k0=r := by
    rw [hJ0]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · rw [SourceFlat.label,show SectionG.SourcePatchLabels.gen 2 285 N 0=(2,0,285) from SourceFlat.gen_left N 0 hn]; rfl
    · rw [SourceFlat.label,show SectionG.SourcePatchLabels.gen 2 285 N 1=(1,2,285) from SourceFlat.gen_right N 0 hn]; rfl
  have main (g : Nat) (hg : g<1797) (n : Fin 3) (h : ∀ U : Nat → Fin 3 → Q2, let I := Labels.recordInput x M
      FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) U →
      U (Labels.faceInTree x M r) ((ord r).index k0)=U (exteriorTreeFace x M g) ((ext g).index n)) :
      FwdB2.FanT m M f (exteriorTreeFace x M g) := by
    have hf' : J i<nFaces N := by unfold J sideFace nFaces; split <;> omega
    apply fan_of_glued_fields m M (Labels.mesh_valid x src hf.1) route f _
      (full_face_tree_lt x src hf.1 M route (J i) hf') (exterior_tree_lt x src hf.1 M route g hg) p ((ext g).index n)
    intro I U hu
    have eqn := retained_root_fields x src hf.1 M route U hu ord hord r 0 i hr (Nat.zero_le _) hi k0 k h0 hk keep
    change U (Labels.faceInTree x M (J 0)) ((ord (J 0)).index k0)=U f p at eqn
    rw [hJ0] at eqn
    exact eqn.symm.trans (h U hu)
  have roots := fun U => port_root_field x src e σ β hf ord ext U hord hext
  have req := fun U => required_root_fields x src e σ β hf U ext hext
  rcases (show r=0 ∨ r=1 by omega) with h|h
  · constructor
    · apply main _ (by rw [h]; decide) 2; intro U I hu; simpa only [h,k0,upperPortBridge,ite_true] using (roots U hu).1
    · apply main _ (by rw [h]; decide) 0; intro U I hu; simpa only [h,k0,upperBaseline,ite_true] using ((roots U hu).1.trans (req U hu).1.symm)
  · constructor
    · apply main _ (by rw [h]; decide) 0; intro U I hu; simpa only [h,k0,upperPortBridge,show ¬(1:Nat)=0 by decide,ite_false] using (roots U hu).2
    · apply main _ (by rw [h]; decide) 1; intro U I hu; simpa only [h,k0,upperBaseline,show ¬(1:Nat)=0 by decide,ite_false] using ((roots U hu).2.trans (req U hu).2.symm)

#print axioms retained_root_identified
#print axioms retained_upper_fans
end
end ConvexUnfolding.SectionK.MixedFaces
