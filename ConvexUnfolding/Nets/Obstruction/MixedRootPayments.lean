module
public import ConvexUnfolding.Nets.TheoremT.MixedBottomPropagation
public import ConvexUnfolding.Nets.TheoremT.MixedUpperPropagation
public import ConvexUnfolding.Nets.Obstruction.MixedUpperSupport
public import ConvexUnfolding.Nets.Obstruction.MixedBottomDisjoint
public import ConvexUnfolding.Nets.Obstruction.MixedRetainedMarks
public import ConvexUnfolding.Nets.Obstruction.StrongRootViewMark
public import ConvexUnfolding.Nets.Obstruction.PhysicalPairCoverage

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Payments for the two upper port families and the eighteen lower support
rows. An all-retained source interval propagates the marked cap root in
the original mesh, including its actual checker corner order.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourceSpokes
noncomputable section

private theorem marked_transfer (m : Mesh) (M : W) (hm : MeshValid m) (hr : RouteValid m M (traversal m M))
    (i j k : Nat) (hi : i<CT.trF m M) (hj : j<CT.trF m M) (hk : k<CT.trF m M) (a b : Fin 3) :
    let v := traversal m M
    MeshGlue.MeshIdentified m M (MeshGlue.toMesh v (i,a.val)) (MeshGlue.toMesh v (j,b.val)) →
    MeshGlue.meshGlueB m M (FwdB2.mfOf m M j) (FwdB2.mfOf m M k) ((visitAt v j).order.index b).val=true →
    ¬PairClasses.Unglued m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M k) := by
  intro v eq mark un
  have bound (f : Nat) (hf : f<CT.trF m M) : FwdB2.mfOf m M f<m.faces.length := by
    exact (hr.2.2.2.2.2.2.1 f (by simpa only [v,CT.trF,CT.trIn,records_length] using hf)).1
  let a' := (visitAt v i).order.index a
  let b' := (visitAt v j).order.index b
  have same : MeshGlue.MeshIdentified m M (FwdB2.mfOf m M i,a'.val) (FwdB2.mfOf m M j,b'.val) := by
    simpa only [MeshGlue.toMesh,MeshGlue.fin3_val,FwdB2.mfOf,a',b',v] using eq
  obtain ⟨d,hd,marked⟩ := (GluedPart.meshGlueB_iff m M hm _ _ b'.val (bound _ hj) (bound _ hk) b'.isLt).mp mark
  have finish := (GluedPart.meshGlueB_iff m M hm _ _ a'.val (bound _ hi) (bound _ hk) a'.isLt).mpr
    ⟨d,hd,same.trans marked⟩
  rw [un.2 a'] at finish
  contradiction

theorem upper_root_payment {x e σ β X Lay V C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (r g a : Nat) (hr : r<2) (hg : UpperFaces r g)
    (ha : 0<a) (han : a≤srcN x) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let f := sideFace (srcN x) r a
    FacePairs.PaidPair x e m M X Lay V (Labels.faceInTree x M f) (exteriorTreeFace x M g) := by
  intro m M f
  let N := srcN x
  let ex := g+(2*N+1)
  let fi := Labels.faceInTree x M
  obtain ⟨k,hk⟩ := side_root_corner N r a (Val.srcN_pos x src hf.1) hr han
  obtain ⟨t,ht⟩ := side_root_corner N r 0 (Val.srcN_pos x src hf.1) hr (Nat.zero_le _)
  have hn : 0<N := Val.srcN_pos x src hf.1
  have top : sideFace N r 0=r := by simp only [sideFace,hn,ite_true,Nat.mul_zero,Nat.zero_add]
  rw [top] at ht
  have contact := upper_propagation_contact src hf v hC hΓ r g a hr ha han k t hk ht
    (actual_upper_support src hf v hC r g hg)
  by_cases fan : FwdB2.FanT m M (fi f) (fi ex)
  · exact Or.inr (Or.inr (Or.inr fan))
  · refine Or.inl ⟨(v.disjoint f ex).mpr contact.1,?_⟩
    intro _ p hp hq
    obtain ⟨keep,_⟩ := contact.2 _ ((v.closed f p).mp hp) ((v.closed ex p).mp hq)
    obtain ⟨first,last⟩ := retained_upper_fans x src e σ β hf r a hr han keep
    rcases hg with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact fan last
    · exact fan first
    · exact fan last
    · exact fan first

private theorem guarded (r g : Nat) (hr : r<2) (hg : g∈bottomFaces r) :
    g∈bottomGuardFaces ∧ hasBoundary 4 g 0=true := by
  have h : r=0 ∨ r=1 := by omega
  have proof (r : Nat) (yes : (bottomFaces r).all (fun g => bottomGuardFaces.contains g && hasBoundary 4 g 0)=true)
      (hg : g∈bottomFaces r) : g∈bottomGuardFaces ∧ hasBoundary 4 g 0=true := by
    obtain ⟨u,t⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes g hg)
    exact ⟨List.contains_iff_mem.mp u,t⟩
  rcases h with rfl|rfl <;> exact proof _ (by decide +kernel) hg

private theorem corner_is_closed (T : Triangle Rat) (k : Fin 3) : Closed T (corner T k) := by
  apply ExteriorSAT.closed_corner
  rcases fin3_cases k with rfl|rfl|rfl <;> simp [corners3,corner]

set_option maxHeartbeats 1000000 in
theorem bottom_root_payment {x e σ β X Lay V C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.weakExterior x e=true)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hBody : FacePairs.BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (r g a : Nat) (hr : r<2) (hg : g∈bottomFaces r) (ha : a<srcN x) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let f := sideFace (srcN x) r a
    let i := Labels.faceInTree x M f
    let j := exteriorTreeFace x M g
    PairClasses.Unglued m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) → FacePairs.PaidPair x e m M X Lay V i j := by
  intro m M f i j un
  let N := srcN x
  let b := 2*N
  let ex := g+(2*N+1)
  let fi := Labels.faceInTree x M
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have gu := bottom_face_range r g hg
  have endf : sideFace N r N=b := by simp only [sideFace,Nat.lt_irrefl,ite_false,b]
  obtain ⟨k,hk⟩ := side_root_corner N r a (Val.srcN_pos x src hf.1) hr (Nat.le_of_lt ha)
  obtain ⟨t,ht⟩ := side_root_corner N r N (Val.srcN_pos x src hf.1) hr (Nat.le_refl _)
  obtain ⟨has,plan⟩ := guarded r g hr hg
  have base := bottom_support_disjoint x src e σ β hf he X Lay V C Γ hD hBody hC hΓ g has
  have hbRoot : SourceFlat.label N b t=r := by rw [←endf]; exact ht
  have contact := bottom_propagation_contact src hf v hC hΓ r g a hr hg ha k t hk hbRoot ((v.disjoint b ex).mp base)
  refine Or.inl ⟨(v.disjoint f ex).mpr contact.1,?_⟩
  intro strong p hp hq
  have cl := (v.closed ex p).mp hq
  obtain ⟨keep,eq⟩ := contact.2 _ ((v.closed f p).mp hp) cl
  have fb : f<nFaces N := by dsimp [f,sideFace,nFaces,N]; split <;> omega
  have bb : b<nFaces N := by dsimp [b,nFaces]; omega
  have eb : ex<nFaces N := by dsimp [ex,nFaces]; omega
  by_cases same : PairClasses.SameAsm N e (FwdB2.mfOf m M (fi b)) (FwdB2.mfOf m M j)
  · have mark := root_view_corner_mark x src e σ β hf strong X C Γ v b ex bb eb (by dsimp [b,ex]; omega) same t (eq ▸ cl)
    have ident := retained_root_identified x src hf.1 M route v.ordS v.sorder r a N hr (Nat.le_of_lt ha)
      (Nat.le_refl _) k t hk ht keep
    change MeshGlue.MeshIdentified m M (MeshGlue.toMesh (traversal m M) (fi f,((v.ordS f).index k).val))
      (MeshGlue.toMesh (traversal m M) (fi (sideFace N r N),((v.ordS (sideFace N r N)).index t).val)) at ident
    rw [endf] at ident
    have mb : b≤2*srcN x := Nat.le_refl _
    simp only [rawOrder,if_pos mb] at mark
    exact marked_transfer m M (Labels.mesh_valid x src hf.1) route i (fi b) j
      (full_face_tree_lt x src hf.1 M route f fb) (full_face_tree_lt x src hf.1 M route b bb)
      (full_face_tree_lt x src hf.1 M route ex eb) _ _ ident mark un
  · have hX1 := ((FwdA.acc_iff Assembly.weakExterior (Ext.x1 Ext.coeffHeight) Assembly.bodyProgram Labels.mesh
        (fun x src hx e => Registered.weakExteriorQ_meaning_final x src e hx) Assembly.body_parse x src hf.1 e).mp he).2.1
    have apart := protected_boundary x src e σ β hf X Lay V C Γ hD hBody hC hΓ hX1 4 g (by omega) gu (Or.inl plan) same
    exact apart p ((v.closed b p).mpr (eq.symm ▸ corner_is_closed _ t)) hq

#print axioms upper_root_payment
#print axioms bottom_root_payment
end
end ConvexUnfolding.SectionK.MixedFaces
