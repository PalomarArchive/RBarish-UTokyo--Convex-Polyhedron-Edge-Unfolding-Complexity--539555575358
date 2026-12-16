module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeFan
public import ConvexUnfolding.Nets.TheoremT.MixedSourceShape

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The top port has one directed side joining its two original roots.
Every nonroot corner of a lower source face lies strictly inside that
side, and the source-column projection along the side is positive.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourceSpokes

theorem upper_face_corners (N : Nat) (hn : 0<N) (P : Nat → Point Rat) (r : Nat) (hr : r<2) :
    let A := face N P r
    (r=0 ∧ A.a=P 2 ∧ A.b=P 0 ∧ label N r 1=r) ∨
      (r=1 ∧ A.a=P 1 ∧ A.b=P 2 ∧ label N r 0=r) := by
  intro A
  have rr : r=0 ∨ r=1 := by omega
  rcases rr with rfl|rfl
  · left; simp only [A,face,label,show SectionG.SourcePatchLabels.gen 2 285 N 0=(2,0,285) from gen_left N 0 hn]
    exact ⟨trivial,trivial,trivial,rfl⟩
  · right; simp only [A,face,label,show SectionG.SourcePatchLabels.gen 2 285 N 1=(1,2,285) from gen_right N 0 hn]
    exact ⟨trivial,trivial,trivial,rfl⟩

theorem reference_column_bound (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o) (j : Nat) (hj : j<srcN x) :
    ∃ y : Rat, refP o (285+j)=(1/2,y) ∧ 0<y ∧ y<rootY := by
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  have z := Fib.SPos.refP_source coeffHeight x src hx o href j (by rw [hN]; exact hj)
  have add := sourceY_bounds _ _ (compressionBits (coeffHeight x)) j hn ht (by rw [hN]; exact hj)
  rw [literalSourceY_eq] at z
  refine ⟨_,z,add.1,?_⟩
  have c := fixed_center_bounds.2
  grind only

private theorem upper_dot (h y : Rat) (hp : 0≤h*y) :
    1/32≤dot (sub (1/2,h) (0,0)) (sub (1/2,y) (0,0)) ∧
      1/32≤dot (sub (1/2,h) (1,0)) (sub (1/2,y) (1,0)) := by
  simp only [dot,sub]
  constructor <;> grind only

theorem upper_reference_geometry (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (r a : Nat) (hr : r<2) (ha : 0<a) (han : a≤srcN x) :
    let N := srcN x
    let P := refP o
    let A := face N P r
    let f := sideFace N r a
    (∀ k : Fin 3, label N f k≠r → 0<orient A.a A.b (corner (face N P f) k)) ∧
    (∀ j, j<N → 1/32≤dot (sub (P 2) (P r)) (sub (P (285+j)) (P r))) ∧
    (∀ u v : Point Rat, det (sub A.b A.a) (sub v u)=rootSign r*det (sub (P 2) (P r)) (sub u v)) ∧
    orient A.a A.b (P r)=0 := by
  intro N P A f
  have hn := Val.srcN_pos x src hx
  obtain ⟨h0,h1,h2⟩ := reference_roots coeffHeight x src hx o href
  change P 0=(0,0) at h0
  change P 1=(1,0) at h1
  change P 2=(1/2,rootY) at h2
  have allp (j : Nat) (hj : j<N) : ∃ y : Rat, P (285+j)=(1/2,y) ∧ 0<y ∧ y<rootY :=
    reference_column_bound x src hx o href j hj
  have ys : 0<rootY := by decide +kernel
  have tops := upper_face_corners N hn P r hr
  change (r=0 ∧ A.a=P 2 ∧ A.b=P 0 ∧ label N r 1=r) ∨
    (r=1 ∧ A.a=P 1 ∧ A.b=P 2 ∧ label N r 0=r) at tops
  have zshape (k : Fin 3) (hk : label N f k≠r) :
      label N f k=1-r ∨ ∃ j, j<N ∧ label N f k=285+j := by
    by_cases hb : a<N
    · have sr : ∃ j, j<N ∧ prevLabel a=285+j := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
        exact ⟨j,by omega,prev_next _⟩
      obtain ⟨j,hj,he⟩ := sr
      right
      rcases tops with ⟨rfl,_⟩|⟨rfl,_⟩
      · simp only [f,sideFace,hb,ite_true,Nat.add_zero,label,gen_left N a hb] at hk ⊢
        rcases Fib.CP.fin3 k with rfl|rfl|rfl
        · exact ⟨j,hj,he⟩
        · exact (hk rfl).elim
        · exact ⟨a,hb,rfl⟩
      · simp only [f,sideFace,hb,ite_true,label,gen_right N a hb] at hk ⊢
        rcases Fib.CP.fin3 k with rfl|rfl|rfl
        · exact (hk rfl).elim
        · exact ⟨j,hj,he⟩
        · exact ⟨a,hb,rfl⟩
    · have eq : f=2*N := by simp only [f,sideFace,hb,ite_false]
      rw [eq,label,gen_base N hn] at hk ⊢
      rcases Fib.CP.fin3 k with rfl|rfl|rfl
      · left; rcases tops with ⟨rfl,_⟩|⟨rfl,_⟩ <;> first | exact (hk rfl).elim | rfl
      · left; rcases tops with ⟨rfl,_⟩|⟨rfl,_⟩ <;> first | exact (hk rfl).elim | rfl
      · exact Or.inr ⟨N-1,by omega,by change 284+N=285+(N-1); omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    rw [corner_face]
    rcases zshape k hk with opp|⟨j,hj,eq⟩
    · rw [opp]
      rcases tops with ⟨rfl,pa,pb,_⟩|⟨rfl,pa,pb,_⟩ <;>
        simp only [pa,pb,Nat.reduceSub,h0,h1,h2,orient] <;> grind only
    · obtain ⟨y,py,hy,ht⟩ := allp j hj
      rw [eq,py]
      rcases tops with ⟨rfl,pa,pb,_⟩|⟨rfl,pa,pb,_⟩ <;>
        simp only [pa,pb,h0,h1,h2,orient] <;> grind only
  · intro j hj
    obtain ⟨y,py,hy,ht⟩ := allp j hj
    have pos := Rat.mul_nonneg (Rat.le_of_lt ys) (Rat.le_of_lt hy)
    rcases tops with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [h2,h0,py]; exact (upper_dot rootY y pos).1
    · rw [h2,h1,py]; exact (upper_dot rootY y pos).2
  · intro u v
    rcases tops with ⟨rfl,pa,pb,_⟩|⟨rfl,pa,pb,_⟩ <;>
      simp only [pa,pb,rootSign,ite_true,show ¬(1:Nat)=0 by decide,ite_false,det,sub] <;> grind only
  · rcases tops with ⟨rfl,pa,pb,_⟩|⟨rfl,pa,pb,_⟩ <;> simp only [pa,pb,orient] <;> grind only

#print axioms upper_reference_geometry
end ConvexUnfolding.SectionK.MixedFaces
