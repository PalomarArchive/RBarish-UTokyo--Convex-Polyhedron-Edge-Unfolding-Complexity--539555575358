module
public import ConvexUnfolding.Nets.Obstruction.MixedLowerDerivative
public import ConvexUnfolding.Nets.Obstruction.PhysicalPairCoverage
public import ConvexUnfolding.Nets.Obstruction.StrictRows
public import ConvexUnfolding.Nets.TheoremT.MixedRootReferenceGrid

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

For the two lower baseline faces, the actual leaf displacement pays the
root row; the other two source corners have a strict reference margin.
The common-frame certificate excludes even boundary contact.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionK.SourcePairs
open ConvexUnfolding.SectionB.FiniteSchedule
noncomputable section

private theorem lower_source_labels (N a r : Nat) (ha : 0<a) (han : a<N) (hr : r<2) :
    let f := sideFace N r a
    SourceFlat.label N f (lowerK r)=r ∧
    ∀ k : Fin 3, k≠lowerK r → ∃ j, j<N ∧ SourceFlat.label N f k=285+j := by
  intro f
  have hi : a≠0 := by omega
  have prev : SourceFlat.prevLabel a=285+(a-1) := by rw [SourceFlat.prevLabel,ite_eq_right hi]; omega
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  all_goals simp only [f,sideFace,ite_eq_left han,Nat.add_zero,SourceFlat.label,SourceFlat.gen_left N a han,
      SourceFlat.gen_right N a han,prev,lowerK,ite_true,show ¬(1:Nat)=0 by decide,ite_false]
  all_goals refine ⟨rfl,?_⟩; intro k hn; rcases CP.fin3 k with rfl|rfl|rfl
  all_goals first | exact False.elim (hn rfl) | exact ⟨a,han,rfl⟩ | exact ⟨a-1,by omega,rfl⟩

theorem exceptional_root_payment {x e σ β X Lay V C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (r g a : Nat) (hr : r<2)
    (hpair : (r=0 ∧ g=139) ∨ (r=1 ∧ g=141)) (ha : 0<a) (han : a<srcN x) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let f := sideFace (srcN x) r a
    FacePairs.PaidPair x e m M X Lay V (Labels.faceInTree x M f) (exteriorTreeFace x M g) := by
  intro m M f
  let N := srcN x
  let k := lowerK r
  let T := srcT x
  let L := compressionBits (coeffHeight x)
  let P := refP v.o
  let R := referenceFace P N e
  let h := g+(2*N+1)
  have actual : g=lowerFace r := by rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have hg : g<1797 := by rcases hpair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have fs : f≤2*N := by change sideFace N r a≤2*N; unfold sideFace; split <;> omega
  have he : ¬h≤2*N := by dsimp only [h]; omega
  have hb : h<nFaces N := by unfold h nFaces; omega
  have fb : f<nFaces N := by unfold nFaces; omega
  have ff : R f=SourceFlat.face N P f := by change referenceFace P N e f=_; rw [referenceFace,ite_eq_left fs]
  have ex : R h=nominalLayout P N e g := by change referenceFace P N e h=_; rw [referenceFace,ite_eq_right he,show h-(2*N+1)=g by dsimp [h]; omega]
  have E : R h=fixedLeaf r := by
    rw [ex,actual]; exact fixed_leaf_physical coeffHeight x src hf.1 v.o v.reference e r hr
  obtain ⟨kr,other⟩ := lower_source_labels N a r ha han hr
  have proot : P r=rootPoint r := by
    obtain ⟨h0,h1,_⟩ := SourceFlat.reference_roots coeffHeight x src hf.1 v.o v.reference
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> assumption
  have vertex : corner (R f) k=rootPoint r := by rw [ff,SourceFlat.corner_face,kr,proot]
  have ht := ReliefSelection.Programs.srcT_pos hf.1
  have hn := Val.srcN_pos x src hf.1
  obtain ⟨_,_,hoN,hoT,_,_,_,_⟩ := reference_source_data coeffHeight x src hf.1 v.o v.reference
  have col (n : Fin 3) (hnk : n≠k) : 1/power 500≤leafValue r (corner (R f) n) := by
    obtain ⟨j,hj,hpos⟩ := other n hnk
    have c := SPos.refP_source coeffHeight x src hf.1 v.o v.reference j (by rw [hoN]; exact hj)
    rw [ff,SourceFlat.corner_face,hpos]
    have rep : P (285+j)=(1/2,literalSourceY N T L j) := by simpa only [hoN,hoT] using c
    rw [rep]
    exact lower_column_margin r hr N T L j hn ht (Nat.le_of_lt hj)
  have deriv := lower_derivative_paid src hf v r a hr (Nat.le_of_lt han) k kr
  have same : lowerFace r+(2*N+1)=h := by rw [←actual]
  change rowGap x≤leafScale r*(rootSign r*det (lowerDirection r) (sub (v.F f k) (v.F (lowerFace r+(2*N+1)) (lowerK r)))) at deriv
  rw [same] at deriv
  have cert := lower_axis_certificate x r hr R v.F f h k E vertex col deriv
  have Xccw := v.ccw src hf.1 hf.2.1 hC h hb
  have Rccw : Counterclockwise (R h) := by rw [ex]; exact nominal_layout_positive _ _ _ (actual_footprint coeffHeight x src hf.1 v.o v.reference) hf.2.1 g hg
  have dis := StrictRows.certAny_closedDisjoint (nFaces N) v.Y R v.F (AdmW 4) C Γ v.rows h f hb fb
    (FwdB2.admW_U3 4 (by decide)) _ _ hC hΓ Xccw Rccw cert
  have physical (p : Point Rat) (a : Closed (X (Labels.faceInTree x M f)) p) (b : Closed (X (exteriorTreeFace x M g)) p) : False :=
    dis _ ((v.closed h p).mp b) ((v.closed f p).mp a)
  exact Or.inl ⟨fun p ⟨a,b⟩ => physical p (TriangleSemantics.interior_closed _ _ a) (TriangleSemantics.interior_closed _ _ b), fun _ => physical⟩

#print axioms exceptional_root_payment
end
end ConvexUnfolding.SectionK.MixedFaces
