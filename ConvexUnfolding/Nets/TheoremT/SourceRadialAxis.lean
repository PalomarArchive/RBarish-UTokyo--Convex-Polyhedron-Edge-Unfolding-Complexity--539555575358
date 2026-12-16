module
public import ConvexUnfolding.Nets.Unfoldings.SourceRadialGeometry
public import ConvexUnfolding.Nets.Unfoldings.CornerRowAxis
public import ConvexUnfolding.Nets.TheoremT.SourcePairMargins

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A paid radial separating axis

The root velocity and, for adjacent levels, the common column velocity
are the only coefficients on which the two flat sectors can touch.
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

theorem lattice_corner_gap (D ds : Rat) (hd : 0<D) (hp : ds≤1/(D*D)) (p q v : Point Rat)
    (ha : Grid D p) (hb : Grid D q) (hc : Grid D v) (h : orient p q v<0) :
    ds≤ -orient p q v := by
  have he : -orient p q v=orient q p v := by unfold orient; grind
  rw [he]
  apply Rat.le_trans hp
  apply det_gap hd (grid_sub ha hb) (grid_sub hc hb)
  change 0<orient q p v
  rw [←he]; grind

theorem radial_inward (A : Triangle Rat) (ha : 0<orient A.a A.b A.c) (r : Nat) (k : Fin 3) :
    0≤orient (corner A (radialStart r)) (corner A (radialEnd r)) (corner A k) := by
  by_cases h : r=0 <;> rcases fin3_cases k with rfl|rfl|rfl <;>
    simp [radialStart,radialEnd,h,corner,orient] at * <;> grind

theorem radial_axis (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (r a b : Nat) (hr : r<2) (hab : a<b) (hb : b≤srcN x) (V : Nat → Fin 3 → Point Rat)
    (dr : Rat) :
    let N := srcN x
    let P := refP o
    let f := sideFace N r a
    let g := sideFace N r b
    let u := sourceU N V
    let score := fun z => rootSign r*det (sub (P (285+a)) (P r)) (sub (u f z) (u g z))
    dr≤score r → (b=a+1 → dr≤score (285+a)) →
    CornerAxis (sideGap x) dr (face N P f) (face N P g) (V f) (V g) := by
  intro N P f g u score hroot hcol
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn
  rw [hT] at ht
  let D := referenceDen x
  have hd : 0<D := Rat.mul_pos base_pos (factor_pos hn ht _)
  have ha : a<N := by omega
  have hf : f≤2*N := by dsimp [f,sideFace]; split <;> omega
  have hg : g≤2*N := by dsimp [g,sideFace]; split <;> omega
  obtain ⟨h0,h1,_⟩ := reference_roots _ x src hx o href
  have pos := reference_source_positive _ x src hx o href f hf
  obtain ⟨hR,hC,hpair⟩ := support_labels N r a hr ha
  refine ⟨radialStart r,radialEnd r,radial_inward _ pos r,?_⟩
  intro k
  let z := label N g k
  have h := radial_lower N r a b P hr hab hb h0 h1 (reference_descends _ x src hx o href) k
  rcases h with h|hh
  · left
    apply lattice_corner_gap D _ hd (paid_side x hn ht) _ _ _
      (source_corner_grid x src hx o href f hf _) (source_corner_grid x src hx o href f hf _)
      (source_corner_grid x src hx o href g hg _) h
  · right
    have witness : ∃ l : Fin 3, (l=radialStart r ∨ l=radialEnd r) ∧ label N f l=z ∧ dr≤score z := by
      rcases hh with h|⟨he,h⟩
      · change z=r at h
        refine ⟨rootEnd r,hpair.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm),hR.trans h.symm,?_⟩
        rw [h]; exact hroot
      · change z=285+a at h
        refine ⟨2,hpair.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.2.symm),hC.trans h.symm,?_⟩
        rw [h]; exact hcol he
    obtain ⟨l,hl,heq,hscore⟩ := witness
    refine ⟨l,hl,?_,?_⟩
    · rw [corner_face,corner_face,heq]
    · rw [radial_vector N r a P hr ha]
      have huf : u f z=V f l := (congrArg (u f) heq.symm).trans (sourceU_corner N hn V f hf l)
      have hug : u g z=V g k := sourceU_corner N hn V g hg k
      simp only [score,huf,hug] at hscore
      have flip (q p v : Point Rat) : det q (sub p v)= -det q (sub v p) := by unfold sub det; grind
      rw [flip _ (V g k) (V f l)]
      grind

#print axioms radial_axis
end
end ConvexUnfolding.SectionK.SourceSpokes
