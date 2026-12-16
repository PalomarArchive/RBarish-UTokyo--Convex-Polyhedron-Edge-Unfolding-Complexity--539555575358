module
public import ConvexUnfolding.Nets.TheoremT.SourceRadialAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Opposite sides at consecutive levels

Only the common column point lies on the upper radial supporting side.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.SourcePairs
noncomputable section

theorem opposed_lower (N r i : Nat) (P : Nat → Point Rat) (hr : r<2) (hi : i+1<N)
    (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hs : ∀ j, j<N → ∃ u v : Rat, P (prevLabel j)=(1/2,u) ∧ P (285+j)=(1/2,v) ∧ 0<v ∧ v<u)
    (k : Fin 3) :
    let A := face N P (sideFace N r i)
    let B := face N P (sideFace N (1-r) (i+1))
    orient (corner A (radialStart r)) (corner A (radialEnd r)) (corner B k)<0 ∨
      label N (sideFace N (1-r) (i+1)) k=285+i := by
  intro A B
  obtain ⟨u,v,hp,hq,hv,huv⟩ := hs i (by omega)
  obtain ⟨w,z,hw,hz,_,hzw⟩ := hs (i+1) hi
  rw [prev_next,hq] at hw
  have eq := congrArg Prod.snd hw
  change v=w at eq
  subst w
  have hh : r=0 ∨ r=1 := by omega
  rcases hh with rfl|rfl
  · simp only [A,B,sideFace,hi,show i<N by omega,ite_true,Nat.add_zero,Nat.sub_zero,
      face_left N P i (by omega),face_right N P (i+1) hi,label,gen_right N (i+1) hi]
    rcases fin3_cases k with rfl|rfl|rfl
    · left; change orient (P 0) (P (285+i)) (P 1)<0; rw [h0,h1,hq]; unfold orient; grind
    · right; exact prev_next i
    · left; change orient (P 0) (P (285+i)) (P (285+(i+1)))<0; rw [h0,hq,hz]; unfold orient; grind
  · simp only [A,B,sideFace,hi,show i<N by omega,ite_true,Nat.sub_self,Nat.add_zero,
      face_right N P i (by omega),face_left N P (i+1) hi,label,gen_left N (i+1) hi]
    rcases fin3_cases k with rfl|rfl|rfl
    · right; exact prev_next i
    · left; change orient (P (285+i)) (P 1) (P 0)<0; rw [h1,h0,hq]; unfold orient; grind
    · left; change orient (P (285+i)) (P 1) (P (285+(i+1)))<0; rw [h1,hq,hz]; unfold orient; grind

theorem opposed_axis (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (r i : Nat) (hr : r<2) (hi : i+1<srcN x) (V : Nat → Fin 3 → Point Rat)
    (dr : Rat) :
    let N := srcN x
    let P := refP o
    let f := sideFace N r i
    let g := sideFace N (1-r) (i+1)
    let u := sourceU N V
    dr≤rootSign r*det (sub (P (285+i)) (P r)) (sub (u f (285+i)) (u g (285+i))) →
    CornerAxis (sideGap x) dr (face N P f) (face N P g) (V f) (V g) := by
  intro N P f g u score
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn
  rw [hT] at ht
  let D := referenceDen x
  have hd : 0<D := Rat.mul_pos base_pos (factor_pos hn ht _)
  have hf : f≤2*N := by dsimp [f,sideFace]; split <;> omega
  have hg : g≤2*N := by dsimp [g,sideFace]; split <;> omega
  obtain ⟨h0,h1,_⟩ := reference_roots _ x src hx o href
  have pos := reference_source_positive _ x src hx o href f hf
  obtain ⟨_,hC,hpair⟩ := support_labels N r i hr (by omega)
  refine ⟨radialStart r,radialEnd r,radial_inward _ pos r,?_⟩
  intro k
  rcases opposed_lower N r i P hr hi h0 h1 (reference_descends _ x src hx o href) k with h|h
  · exact Or.inl (lattice_corner_gap D _ hd (paid_side x hn ht) _ _ _
      (source_corner_grid x src hx o href f hf _) (source_corner_grid x src hx o href f hf _)
      (source_corner_grid x src hx o href g hg _) h)
  · right
    refine ⟨2,hpair.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.2.symm),?_,?_⟩
    · rw [corner_face,corner_face,h,hC]
    · rw [radial_vector N r i P hr (by omega)]
      have huf : u f (285+i)=V f 2 := (congrArg (u f) hC.symm).trans (sourceU_corner N hn V f hf 2)
      have hug : u g (285+i)=V g k := (congrArg (u g) h.symm).trans (sourceU_corner N hn V g hg k)
      rw [huf,hug] at score
      have flip (q p v : Point Rat) : det q (sub p v)= -det q (sub v p) := by unfold sub det; grind
      rw [flip _ (V g k) (V f 2)]
      grind

#print axioms opposed_axis
end
end ConvexUnfolding.SectionK.SourceSpokes
