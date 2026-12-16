module
public import ConvexUnfolding.Nets.TheoremT.MixedRootView
public import ConvexUnfolding.Nets.TheoremT.MixedRootGluing
public import ConvexUnfolding.Nets.TheoremT.MixedRootSourceWalk
public import ConvexUnfolding.Nets.TheoremT.SourceRawFrame
public import ConvexUnfolding.Nets.TheoremT.BoundPhysical

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual decoded route gives a literal finite disk, an actual strain
field on the source, and exact equivalence to the original checker pair.
All supporting lines and cut increments are compared in this same disk.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourcePairs ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionC.SourceCurvatureMargin
noncomputable section

structure RootView (x e M : W) (X : Nat → Triangle Rat) (C Γ : Rat) where
  o : SectionD.BinarySourceAssembly.Output
  s : Triangle Rat
  t : Triangle Rat
  ordS : Nat → Order
  ordE : Nat → Order
  Bod : Nat → Triangle Rat
  U : Nat → Fin 3 → Point Rat
  reference : Con.reference coeffHeight x=some o
  nondeg : Nondegenerate s
  gram : RootGram s t
  body : Unfolding (Labels.recordInput x M) Bod
  sorder : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
    Labels.recordLabel x M (Labels.faceInTree x M f) ((ordS f).index k)=SourceFlat.label (srcN x) f k
  eorder : ExteriorOrderLabels x M ordE
  glued : let I := Labels.recordInput x M
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) U
  strain : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (refP o))
      (fun f k => refH o (SourceFlat.label (srcN x) f k)) 0 (sourceFrameField s t x M ordS U)
  exteriorStrain : FieldStrain 1797 (nominalLayout (refP o) (srcN x) e)
    (nominalHeight (refP o) (refH o) (srcN x) e) 0 (exteriorFrameField s t x M ordE U)
  rows : let ord := rawOrder (srcN x) ordS ordE
    CorTF (nFaces (srcN x)) (literalBody s t (Labels.faceInTree x M) ord Bod)
      (referenceFace (refP o) (srcN x) e) (literalField s t (Labels.faceInTree x M) ord U) (AdmW 4) C Γ
  closed : let Y := literalBody s t (Labels.faceInTree x M) (rawOrder (srcN x) ordS ordE) Bod
    ∀ f p, Closed (X (Labels.faceInTree x M f)) p ↔ Closed (Y f) (inversePoint s t p)
  disjoint : let Y := literalBody s t (Labels.faceInTree x M) (rawOrder (srcN x) ordS ordE) Bod
    ∀ f g, InteriorsDisjoint (X (Labels.faceInTree x M f)) (X (Labels.faceInTree x M g)) ↔ InteriorsDisjoint (Y f) (Y g)

def RootView.Y {x e M X C Γ} (v : RootView x e M X C Γ) :=
  literalBody v.s v.t (Labels.faceInTree x M) (rawOrder (srcN x) v.ordS v.ordE) v.Bod
def RootView.F {x e M X C Γ} (v : RootView x e M X C Γ) :=
  literalField v.s v.t (Labels.faceInTree x M) (rawOrder (srcN x) v.ordS v.ordE) v.U

theorem actual_root_view (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (X Lay : SectionJ.Fib.RLayout)
    (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hBody : FacePairs.BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ) :
    Nonempty (RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ) := by
  let M := FwdC.fwd (Labels.mesh x) x e σ β
  let N := srcN x
  let id := Labels.faceInTree x M
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  obtain ⟨o,Bod,q,U,href,hB,hq,hU,hT,rfl,rfl,rfl⟩ := hBody
  obtain ⟨s,t,ordS,ordE,hS,hE,hs,hg,hp⟩ := full_forward_raw_frame x src e σ β hf o href q hq
  have place (f : Nat) (hb : f≤2*N) :
      permute (ordS f) (q (id f))=mapTriangle (normalize s t) (SourceFlat.face N (refP o) f) := by
    have each (k : Fin 3) : corner (q (id f)) ((rawOrder N ordS ordE f).index k)=normalize s t (corner (referenceFace (refP o) N e f) k) := hp f (by unfold nFaces; omega) k
    simp only [show srcN x=N from rfl,rawOrder,referenceFace,if_pos hb] at each
    have eq (k : Fin 3) : corner (permute (ordS f) (q (id f))) k=
        corner (mapTriangle (normalize s t) (SourceFlat.face N (refP o) f)) k := by
      rw [corner_permute,corner_map]; exact each k
    exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (eq 0) (eq 1) (eq _)
  have strain := source_order_field_strain x src hf.1 M route o q U hU.2 ordS hS s t place
  have exteriorPlace (j : Nat) (hj : j<1797) :
      permute (ordE j) (q (exteriorTreeFace x M j))=mapTriangle (normalize s t) (nominalLayout (refP o) N e j) := by
    let f := j+(2*N+1)
    have hn : ¬f≤2*N := by dsimp [f]; omega
    have sub : f-(2*N+1)=j := Nat.add_sub_cancel _ _
    have each (k : Fin 3) : corner (q (id f)) ((rawOrder N ordS ordE f).index k)=normalize s t (corner (referenceFace (refP o) N e f) k) := hp f (by unfold nFaces; dsimp [f,N]; omega) k
    simp only [show srcN x=N from rfl,rawOrder,referenceFace,if_neg hn,sub] at each
    have eq (k : Fin 3) : corner (permute (ordE j) (q (exteriorTreeFace x M j))) k=
        corner (mapTriangle (normalize s t) (nominalLayout (refP o) N e j)) k := by
      rw [corner_permute,corner_map]; exact each k
    exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (eq 0) (eq 1) (eq _)
  have estrain := exterior_order_field_strain x src hf.1 M route o q U hU.2 ordE hE e s t exteriorPlace
  refine ⟨⟨o,s,t,ordS,ordE,Bod,U,href,hs,hg,hB,hS,hE,hU.1,strain,estrain,?_,?_,?_⟩⟩
  · exact literal_corT s t hs hg _ _ id (fun f p => full_face_tree_lt x src hf.1 M route f p)
      (rawOrder N ordS ordE) Bod q _ U C Γ hT hp
  · intro Y f p
    have perm : Closed (CP.pX (FwdB2.sgnP q) Bod (id f)) p ↔ Closed (Bod (id f)) p := by
      unfold CP.pX FwdB2.sgnP
      split
      · rw [FwdB2.pt_id]
      · exact SectionI.Strong.Restrict.closed_permute .acb (Bod (id f)) p
    exact perm.trans (literal_closed s t hs hg id _ Bod f p)
  · intro Y f g
    have perm (i : Nat) (p : Point Rat) : Interior (CP.pX (FwdB2.sgnP q) Bod i) p ↔ Interior (Bod i) p := by
      apply FwdB2.interior_pt_iff
      unfold FwdB2.sgnP; split <;> simp
    have eq : InteriorsDisjoint (CP.pX (FwdB2.sgnP q) Bod (id f)) (CP.pX (FwdB2.sgnP q) Bod (id g)) ↔
        InteriorsDisjoint (Bod (id f)) (Bod (id g)) := by
      simp only [InteriorsDisjoint,perm]
    exact eq.trans (literal_disjoint s t hs hg id _ Bod f g)

theorem RootView.walk_marked {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (r a b : Nat) (hr : r<2) (hab : a≤b) (hb : b≤srcN x) (ka kb : Fin 3)
    (ha : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ka=r)
    (hb' : SourceFlat.label (srcN x) (sideFace (srcN x) r b) kb=r)
    (q : Point Rat) (d : Rat) (hd : 0≤d)
    (hq : ∀ j, j<srcN x → d≤dot q (sub (refP v.o (285+j)) (refP v.o r))) :
    let f := sideFace (srcN x) r a
    let g := sideFace (srcN x) r b
    ((∀ i, a≤i → i<b → SectionG.SourcePatchDual.bit (BE.SW (srcN x) (FwdC.fwd (Labels.mesh x) x e σ β)) (3*i+1+r)=true) ∧
      corner (v.Y f) ka=corner (v.Y g) kb) ∨
      d*halfMass (srcT x)≤rootSign r*det q (sub (v.F f ka) (v.F g kb)) := by
  intro f g
  let N := srcN x
  let M := FwdC.fwd (Labels.mesh x) x e σ β
  let U := sourceFrameField v.s v.t x M v.ordS v.U
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have fn : f≤2*N := by dsimp [f,sideFace,N]; split <;> omega
  have gn : g≤2*N := by dsimp [g,sideFace,N]; split <;> omega
  rcases actual_projected_walk x src e σ β hf v.o v.reference v.U v.ordS v.s v.t r a b hr hab hb q d hd hq
      v.glued v.sorder v.strain with keep|paid
  · left
    refine ⟨keep,?_⟩
    have eq := retained_root_positions x src hf.1 M route v.Bod v.body v.ordS v.sorder r a b hr hab hb ka kb ha hb' keep
    simp only [RootView.Y,literal_body_corner,show srcN x=N from rfl,rawOrder,if_pos fn,if_pos gn]
    exact congrArg (inversePoint v.s v.t) eq
  · right
    have qa := sourceU_corner N (Val.srcN_pos x src hf.1) U f fn ka
    have qb := sourceU_corner N (Val.srcN_pos x src hf.1) U g gn kb
    rw [ha] at qa
    rw [hb'] at qb
    change d*halfMass (srcT x)≤rootSign r*det q (sub (sourceU N U f r) (sourceU N U g r)) at paid
    rw [qa,qb] at paid
    simpa only [U,sourceFrameField,M,RootView.F,literalField,show srcN x=N from rfl,rawOrder,if_pos fn,if_pos gn] using paid

theorem RootView.walk {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (r a b : Nat) (hr : r<2) (hab : a≤b) (hb : b≤srcN x) (ka kb : Fin 3)
    (ha : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ka=r)
    (hb' : SourceFlat.label (srcN x) (sideFace (srcN x) r b) kb=r)
    (q : Point Rat) (d : Rat) (hd : 0≤d)
    (hq : ∀ j, j<srcN x → d≤dot q (sub (refP v.o (285+j)) (refP v.o r))) :
    let f := sideFace (srcN x) r a
    let g := sideFace (srcN x) r b
    corner (v.Y f) ka=corner (v.Y g) kb ∨
      d*halfMass (srcT x)≤rootSign r*det q (sub (v.F f ka) (v.F g kb)) := by
  exact (v.walk_marked src hf r a b hr hab hb ka kb ha hb' q d hd hq).imp And.right id

#print axioms actual_root_view
#print axioms RootView.walk
end
end ConvexUnfolding.SectionK.MixedFaces
