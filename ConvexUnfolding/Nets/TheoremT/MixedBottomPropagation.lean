module
public import ConvexUnfolding.Nets.TheoremT.MixedBottomReferenceSides
public import ConvexUnfolding.Nets.TheoremT.MixedRootReferenceGrid
public import ConvexUnfolding.Nets.TheoremT.MixedRootSupportTransfer
public import ConvexUnfolding.Nets.TheoremT.MixedSupportContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Any supporting edge of the actual bottom cap and a lower exterior
sector also separates that sector from an earlier source face. Strict
positional margins handle the other source corners. At its repeated
root, a retained interval identifies the body points; a broken interval
provides a strict signed determinant in the actual first-order field.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourceSpokes ConvexUnfolding.SectionK.SourcePairs
open ConvexUnfolding.SectionC.SourceCurvatureMargin
noncomputable section

def signedDirection (r : Nat) (sg : Rat) (e : Point Rat) : Point Rat :=
  (rootSign r*sg*e.1,rootSign r*sg*e.2)

theorem signedDirection_dot (r : Nat) (sg : Rat) (e d : Point Rat) :
    dot (signedDirection r sg e) d=rootSign r*sg*dot e d := by unfold signedDirection dot; grind only

theorem signedDirection_det (r : Nat) (sg : Rat) (e d : Point Rat) :
    rootSign r*det (signedDirection r sg e) d=sg*det e d := by
  by_cases h : r=0 <;> simp only [rootSign,signedDirection,det,h,ite_true,ite_false] <;> grind only

private theorem pay_two (a b c d : Rat) (h : a<b) (k : 2*b≤c) (t : c≤d) : 2*a<d := by grind only

theorem bottom_propagation_contact {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (r g a : Nat) (hr : r<2) (hg : g∈bottomFaces r)
    (ha : a<srcN x) (ks kb : Fin 3)
    (hks : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ks=r)
    (labelB : SourceFlat.label (srcN x) (2*srcN x) kb=r) :
    let N := srcN x
    let s := sideFace N r a
    let b := 2*N
    let ex := g+(2*N+1)
    InteriorsDisjoint (v.Y b) (v.Y ex) →
    RootContact (v.Y s) (v.Y ex) (corner (v.Y b) kb)
      (∀ i, a≤i → i<N → SectionG.SourcePatchDual.bit (BE.SW N (FwdC.fwd (Labels.mesh x) x e σ β)) (3*i+1+r)=true) := by
  intro N s b ex boundary
  let R := referenceFace (refP v.o) N e
  have upper := bottom_face_range r g hg
  have bs : s≤2*N := by dsimp [s,sideFace]; split <;> omega
  have bb : b≤2*N := Nat.le_refl _
  have bx : ¬ex≤2*N := by dsimp [ex]; omega
  have sb : s<nFaces N := by unfold nFaces; omega
  have bt : b<nFaces N := by unfold nFaces; omega
  have et : ex<nFaces N := by dsimp [ex,nFaces]; omega
  have off : ex-(2*N+1)=g := by dsimp [ex]; omega
  have RB : R b=SourceFlat.face N (refP v.o) b := by simp only [R,referenceFace,if_pos bb]
  have RE : R ex=nominalLayout (refP v.o) N e g := by simp only [R,referenceFace,if_neg bx,off]
  have RS : R s=SourceFlat.face N (refP v.o) s := by simp only [R,referenceFace,if_pos bs]
  have ccB := v.ccw src hf.1 hf.2.1 hC b bt
  have ccE := v.ccw src hf.1 hf.2.1 hC ex et
  have endf : sideFace N r N=b := by simp only [sideFace,Nat.lt_irrefl,ite_false,b]
  have hkb : SourceFlat.label N (sideFace N r N) kb=r := endf.symm ▸ labelB
  apply extend_cap_contact (v.Y b) (v.Y ex) (v.Y s) ks (corner (v.Y b) kb) _ ccB ccE boundary
  intro o i A Q sg sup
  let c := if o then 1 else 0
  let f := if o then ex else b
  let q := if o then b else ex
  have fc : f<nFaces N := by cases o <;> first | exact et | exact bt
  have qc : q<nFaces N := by cases o <;> first | exact et | exact bt
  have cc : c<2 := by cases o <;> decide
  have eqSg : sg=onSourceSide c := by cases o <;> rfl
  have sig : onSourceSide c=1 ∨ onSourceSide c= -1 := by cases o <;> decide
  have YA : A=v.Y f := by cases o <;> rfl
  have YQ : Q=v.Y q := by cases o <;> rfl
  have AA : (if c=0 then SourceFlat.face N (refP v.o) b else nominalLayout (refP v.o) N e g)=R f := by
    cases o
    · exact RB.symm
    · exact RE.symm
  have QQ : (if c=0 then nominalLayout (refP v.o) N e g else SourceFlat.face N (refP v.o) b)=R q := by
    cases o
    · exact RE.symm
    · exact RB.symm
  have prop := bottom_reference_sides x src hf.1 v.o v.reference e hf.2.1 r g a c hr hg ha cc i
  change (∃ j : Fin 3, _) ∨ _ at prop
  rw [AA,QQ,←RS] at prop
  rcases prop with ⟨j,fail⟩|⟨hz,strict,proj⟩
  · have row : sideGap x≤1*orient (corner (R f) i) (corner (R f) (nextK i)) (corner (R q) j) := by
      rw [Rat.one_mul]; exact fail
    have h := v.positive hC f q fc qc i (nextK i) j 1 (Or.inl rfl) row
    have sgu := sup j
    rw [YA,YQ] at sgu
    exact False.elim ((Rat.not_lt.mpr sgu) h)
  · rw [eqSg,YA]
    have pos (k : Fin 3) (hk : SourceFlat.label N s k≠r) :
        0<onSourceSide c*orient (corner (v.Y f) i) (corner (v.Y f) (nextK i)) (corner (v.Y s) k) :=
      v.positive hC f s fc sb i (nextK i) k _ sig (strict k hk)
    constructor
    · intro k hk
      exact pos k (fun h => hk (source_label_injective (Val.srcN_pos x src hf.1) bs (h.trans hks.symm)))
    · let k := ks
      have hk : SourceFlat.label N s k=r := hks
      let edge := sub (corner (R f) (nextK i)) (corner (R f) i)
      have weak : 0≤onSourceSide c*orient (corner (v.Y f) i) (corner (v.Y f) (nextK i)) (corner (v.Y b) kb) := by
        cases o with
        | false => exact signed_cyclic_inside (v.Y b) 1 (by simpa only [Rat.one_mul,Counterclockwise] using ccB) i kb
        | true =>
          have h := sup kb
          change 1*orient (corner (v.Y ex) i) (corner (v.Y ex) (nextK i)) (corner (v.Y b) kb)≤0 at h
          change 0≤(-1:Rat)*orient (corner (v.Y ex) i) (corner (v.Y ex) (nextK i)) (corner (v.Y b) kb)
          grind only
      have pB : corner (R b) kb=refP v.o r := by rw [RB,SourceFlat.corner_face,labelB]
      have pS : corner (R s) k=refP v.o r := by rw [RS,SourceFlat.corner_face,hk]
      have walk := v.walk_marked src hf r a N hr (by omega) (Nat.le_refl _) k kb hk hkb
        (signedDirection r (onSourceSide c) edge) (1/32) (by decide +kernel) (fun j hj => by rw [signedDirection_dot]; exact proj j hj)
      rw [endf] at walk
      rcases walk with ⟨keep,eq⟩|jump
      · exact Or.inr ⟨keep,eq,eq.symm ▸ weak⟩
      · rw [signedDirection_det] at jump
        have paid := support_mass_paid (SectionB.FiniteSchedule.rowGapExponent (coeffHeight x))
          (SectionB.FiniteSchedule.compressionBits (coeffHeight x)) N (srcT x) (ReliefSelection.Programs.srcT_pos hf.1)
        exact Or.inl (transfer_support_root _ _ _ _ C Γ v.rows f b s fc bt sb i (nextK i) kb k
          _ sig (pB.trans pS.symm) (by rw [pB]; exact hz) weak (pay_two _ _ _ _ hΓ paid jump))

#print axioms bottom_propagation_contact
end
end ConvexUnfolding.SectionK.MixedFaces
