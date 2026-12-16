module
public import ConvexUnfolding.Nets.Tables.ReliefCaseGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common chart rank and carrier edge for every emitted contact row
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionJ.Registered
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.SectionK.ExteriorSAT ConvexUnfolding.SectionK.ExteriorOverlap

theorem passes_two_sides (a b : Nat) (p d u : Q2) (hd : d=u ∨ d=scale2 (-1) u)
    (ha : ∀ i : Fin 3, det2 d (sub2 (trianglePoint a i.val) p)≤0)
    (hb : ∀ i : Fin 3, 0≤det2 d (sub2 (trianglePoint b i.val) p)) : supportsAt a b p u=true := by
  have neg (d v : Q2) : det2 (scale2 (-1) d) v= -(det2 d v) := by unfold det2 scale2; grind
  simp only [supportsAt,Bool.or_eq_true,Bool.and_eq_true]
  rcases hd with rfl|rfl
  · left; exact ⟨List.all_eq_true.mpr (fun i hi => _root_.decide_eq_true (ha ⟨i,List.mem_range.mp hi⟩)),
      List.all_eq_true.mpr (fun i hi => _root_.decide_eq_true (hb ⟨i,List.mem_range.mp hi⟩))⟩
  · right; constructor
    · apply List.all_eq_true.mpr; intro i hi; apply _root_.decide_eq_true
      have h := hb ⟨i,List.mem_range.mp hi⟩
      rw [neg] at h
      grind
    · apply List.all_eq_true.mpr; intro i hi; apply _root_.decide_eq_true
      have h := ha ⟨i,List.mem_range.mp hi⟩
      rw [neg] at h
      grind

theorem row_chart_support {P : Nat → Q2} {N : Nat} {e : W} {sheet : Nat → Fin 7}
    (hc : ChartData P N e sheet) (hP : FootprintAt P N) (hd : decode N e=true)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    let a := pack (sheet f).val f r.1
    let b := pack (sheet g).val g r.2.1
    rankOf a=rankOf b ∧ ∃ (onFirst : Bool) (k : Nat), k<3 ∧
      let u := caseAxis a b onFirst k
      (r.2.2=u ∨ r.2.2=scale2 (-1) u) ∧ supportsAt a b (pointOf a) u=true ∧
      ∃ t : Rat, t≠0 ∧ r.2.2=scale2 t (normalized u) := by
  let a := pack (sheet f).val f r.1
  let b := pack (sheet g).val g r.2.1
  let q := nominalLayout P N e
  obtain ⟨hf,hg,ha,hb,hcommon,_⟩ := isRow_geometry P N e hP f g r hr
  let i : Fin 3 := ⟨r.1,ha⟩
  let j : Fin 3 := ⟨r.2.1,hb⟩
  have ptA : pointOf a=corner (q f) i := packed_point_corner hc f hf i
  have pts : corner (q f) i=corner (q g) j := by rw [located_corner,located_corner]; exact hcommon
  have ptB : pointOf b=corner (q g) j := packed_point_corner hc g hg j
  have ra := packed_point_rank (sheet f) f r.1 hf ha (hc f hf).1
  have rb := packed_point_rank (sheet g) g r.2.1 hg hb (hc g hg).1
  refine ⟨equal_ranks _ _ ra.1 rb.1 (ra.2.trans (ptA.trans (pts.trans (ptB.symm.trans rb.2.symm)))),?_⟩
  obtain ⟨_,_,hcl⟩ := isRow_classifier P N e f g r hr
  obtain ⟨_,_,_,hd'⟩ := classify_row_support _ _ _ hcl
  change r.2.2∈axisDirections (corners3 (q f)) (corners3 (q g)) at hd'
  have hS := axis_support (q f) (q g) (nominal_layout_positive P N e hP hd f hf)
    (nominal_layout_positive P N e hP hd g hg) r.2.2 hd'
  obtain ⟨onFirst,k,sg,hsg,he⟩ := edge_direction_carrier _ _ _ hd'
  let u := caseAxis a b onFirst k.val
  have hsigned (v : Q2) (h : r.2.2=scale2 sg (scale2 (-1) v)) : r.2.2=v ∨ r.2.2=scale2 (-1) v := by
    rw [h]
    rcases hsg with rfl|rfl
    · right; apply Prod.ext <;> unfold scale2 <;> grind
    · left; apply Prod.ext <;> unfold scale2 <;> grind
  have sign : r.2.2=u ∨ r.2.2=scale2 (-1) u := by
    apply hsigned
    cases onFirst
    · change r.2.2=scale2 sg (edgeDir (corners3 (q g)) k.val) at he
      rw [packed_edge hc g r.2.1 hg hb k] at he
      exact he
    · change r.2.2=scale2 sg (edgeDir (corners3 (q f)) k.val) at he
      rw [packed_edge hc f r.1 hf ha k] at he
      exact he
  refine ⟨onFirst,k.val,k.isLt,sign,?_,normalize_signed_axis _ _ sign hS.1⟩
  have mem (s : Triangle Rat) (z : Fin 3) : corner s z∈corners3 s := by
    rcases SectionI.Fib.CP.fin3 z with rfl|rfl|rfl <;> simp [corners3,corner]
  apply passes_two_sides _ _ _ _ _ sign
  · intro z
    have h := hS.2 (corner (q f) z) (mem _ _) (corner (q g) j) (mem _ _)
    rw [packed_triangle_corner hc f r.1 hf ha z,ptA,pts]
    unfold projection at h; unfold det2 sub2; grind
  · intro z
    have h := hS.2 (corner (q f) i) (mem _ _) (corner (q g) z) (mem _ _)
    rw [packed_triangle_corner hc g r.2.1 hg hb z,ptA]
    unfold projection at h; unfold det2 sub2; grind

#print axioms row_chart_support
end ConvexUnfolding.SectionK.ReliefPackets.Winding
