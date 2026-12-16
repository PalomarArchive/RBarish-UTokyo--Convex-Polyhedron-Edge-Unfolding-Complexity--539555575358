module
public import ConvexUnfolding.Nets.Heights.WordPrograms
public import ConvexUnfolding.Nets.TheoremT.MixedActualRootView
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryPhysical
public import ConvexUnfolding.Nets.TheoremT.SourcePairMargins

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Every nonzero corner area on the literal grid pays for a signed finite
test. In particular each physical triangle in the literal view has the
same counterclockwise orientation as its reference triangle.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourcePairs ConvexUnfolding.SectionK.ExteriorGrid
noncomputable section

theorem mixed_grid_corner (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (f : Nat) (hf : f<nFaces (srcN x)) (k : Fin 3) :
    Grid (referenceDen x) (corner (referenceFace (refP o) (srcN x) e f) k) := by
  by_cases h : f≤2*srcN x
  · rw [referenceFace,if_pos h]; exact source_corner_grid x src hx o href f h k
  · rw [referenceFace,if_neg h,nominal_corner_table]
    exact exterior_corner_combined x src hx o href e _ (by unfold nFaces at hf; omega) k

theorem RootView.paid {x e M X C Γ} (v : RootView x e M X C Γ) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (f g : Nat) (hf : f<nFaces (srcN x)) (hg : g<nFaces (srcN x))
    (a b k : Fin 3) (sg : Rat) (hsg : sg=1 ∨ sg= -1) :
    let R := referenceFace (refP v.o) (srcN x) e
    0<sg*orient (corner (R f) a) (corner (R f) b) (corner (R g) k) →
      sideGap x≤sg*orient (corner (R f) a) (corner (R f) b) (corner (R g) k) := by
  intro R h
  have hn := Val.srcN_pos x src hx
  have ht := ReliefSelection.Programs.srcT_pos hx
  have hd : 0<referenceDen x := Rat.mul_pos base_pos (factor_pos hn ht _)
  have gap (u w : Fin 3) (hp : 0<orient (corner (R f) u) (corner (R f) w) (corner (R g) k)) :
      sideGap x≤orient (corner (R f) u) (corner (R f) w) (corner (R g) k) :=
    Rat.le_trans (paid_side x hn ht) (det_gap hd
      (grid_sub (mixed_grid_corner x src hx _ v.reference e f hf w) (mixed_grid_corner x src hx _ v.reference e f hf u))
      (grid_sub (mixed_grid_corner x src hx _ v.reference e g hg k) (mixed_grid_corner x src hx _ v.reference e f hf u)) hp)
  rcases hsg with rfl|rfl
  · simpa only [Rat.one_mul] using gap a b (by simpa only [Rat.one_mul] using h)
  · have flip : -orient (corner (R f) a) (corner (R f) b) (corner (R g) k)=
        orient (corner (R f) b) (corner (R f) a) (corner (R g) k) := by unfold orient; grind only
    simpa only [Rat.neg_mul,Rat.one_mul,flip] using gap b a (by simpa only [Rat.neg_mul,Rat.one_mul,flip] using h)

theorem RootView.positive {x e M X C Γ} (v : RootView x e M X C Γ) (hC : C<sideGap x)
    (f g : Nat) (hf : f<nFaces (srcN x)) (hg : g<nFaces (srcN x)) (a b k : Fin 3)
    (sg : Rat) (hsg : sg=1 ∨ sg= -1) :
    let R := referenceFace (refP v.o) (srcN x) e
    sideGap x≤sg*orient (corner (R f) a) (corner (R f) b) (corner (R g) k) →
      0<sg*orient (corner (v.Y f) a) (corner (v.Y f) b) (corner (v.Y g) k) := by
  intro R h
  have trans {u w z : Rat} (h1 : u<w) (h2 : w≤z) : u<z := by grind only
  exact transfer_corner _ _ _ _ _ _ v.rows f g hf hg a b k sg hsg (trans hC h)

theorem RootView.ccw {x e M X C Γ} (v : RootView x e M X C Γ) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (hd : SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e=true)
    (hC : C<sideGap x) (f : Nat) (hf : f<nFaces (srcN x)) : Counterclockwise (v.Y f) := by
  let R := referenceFace (refP v.o) (srcN x) e
  have p : Counterclockwise (R f) := by
    by_cases h : f≤2*srcN x
    · change Counterclockwise (referenceFace _ _ _ f)
      rw [referenceFace,if_pos h]
      exact SourceFlat.reference_source_positive coeffHeight x src hx v.o v.reference f h
    · change Counterclockwise (referenceFace _ _ _ f)
      rw [referenceFace,if_neg h]
      exact nominal_layout_positive _ _ _ (actual_footprint _ x src hx v.o v.reference) hd _ (by unfold nFaces at hf; omega)
  have own : 0<1*orient (corner (R f) 0) (corner (R f) 1) (corner (R f) 2) := by
    rw [Rat.one_mul]; exact p
  have good := v.paid src hx f f hf hf 0 1 2 1 (Or.inl rfl) own
  have physical := v.positive hC f f hf hf 0 1 2 1 (Or.inl rfl) good
  rw [Rat.one_mul] at physical
  exact physical

#print axioms RootView.ccw
end
end ConvexUnfolding.SectionK.MixedFaces
