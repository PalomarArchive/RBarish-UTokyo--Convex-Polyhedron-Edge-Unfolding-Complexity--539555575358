module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseCase
public import ConvexUnfolding.Nets.TheoremT.ExteriorCandidateSupport
public import ConvexUnfolding.Nets.TheoremT.ExteriorActualRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSheetRank
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridSound
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefWindingNormalizedAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Geometric interpretation of chart-packed exterior corners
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

def ChartData (P : Nat → Q2) (N : Nat) (e : W) (sheet : Nat → Fin 7) : Prop :=
  ∀ f, f<1797 → ((sheet f).val=6 ↔ f<561) ∧ ((sheet f).val<6 → OnLowerSheet N e f (sheet f).val) ∧
    ∀ k : Fin 3, tableCorner P N e f k=imageQ (sheet f).val (fpPt (Labels.labelAt (F0 f) k))

theorem packed_triangle_corner {P : Nat → Q2} {N : Nat} {e : W} {sheet : Nat → Fin 7}
    (hc : ChartData P N e sheet) (f k : Nat) (hf : f<1797) (hk : k<3) (i : Fin 3) :
    trianglePoint (pack (sheet f).val f k) i.val=corner (nominalLayout P N e f) i := by
  obtain ⟨hs,hh,_⟩ := unpack (sheet f).val f k hf hk
  have hvalid := face_slot (sheet f) f hf (hc f hf).1 i
  simp only [trianglePoint,hs,hh,placedPoint,label]
  rw [←labelAt_HGTcorner _ i,relative_image _ _ (slot_label_bound hvalid),←(hc f hf).2.2 i,nominal_corner_table]

theorem packed_point_corner {P : Nat → Q2} {N : Nat} {e : W} {sheet : Nat → Fin 7}
    (hc : ChartData P N e sheet) (f : Nat) (hf : f<1797) (k : Fin 3) :
    pointOf (pack (sheet f).val f k.val)=corner (nominalLayout P N e f) k := by
  change trianglePoint _ (cornerOf _)=_
  rw [(unpack _ _ _ hf k.isLt).2.2]
  exact packed_triangle_corner hc f k.val hf k.isLt k

theorem packed_point_rank (j : Fin 7) (f k : Nat) (hf : f<1797) (hk : k<3) (hj : j.val=6 ↔ f<561) :
    let v := pack j.val f k
    rankOf v<4004 ∧ scaledPoint latticeDen (rankPoint (rankOf v))=pointOf v := by
  have h := face_slot j f hf hj ⟨k,hk⟩
  obtain ⟨hr,hq⟩ := valid_rank j _ h
  obtain ⟨hs,hh,hd⟩ := unpack j.val f k hf hk
  simp only [rankOf,pointOf,hs,hh,hd,label,placedPoint]
  change rankAt j.val (Labels.labelAt (F0 f) ⟨k,hk⟩)<4004 ∧ _
  exact ⟨hr,congrArg (scaledPoint latticeDen) hq⟩

theorem edge_direction_carrier (s t : List Q2) (d : Q2) (h : d∈axisDirections s t) :
    ∃ onFirst : Bool, ∃ k : Fin 3, ∃ sg : Rat, (sg=1 ∨ sg= -1) ∧
      d=scale2 sg (edgeDir (if onFirst then s else t) k.val) := by
  obtain ⟨c,hm,he⟩ := List.mem_map.mp h
  obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨sg,hsg,hc⟩ := List.mem_map.mp hm
  subst c
  have hi' : i<3 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
  have hh : sg=1 ∨ sg= -1 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hsg; exact hsg.symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact ⟨true,⟨i,hi'⟩,sg,hh,he.symm⟩
  · exact ⟨false,⟨i,hi'⟩,sg,hh,he.symm⟩

theorem packed_edge {P : Nat → Q2} {N : Nat} {e : W} {sheet : Nat → Fin 7}
    (hc : ChartData P N e sheet) (f k : Nat) (hf : f<1797) (hk : k<3) (i : Fin 3) :
    edgeDir (corners3 (nominalLayout P N e f)) i.val=scale2 (-1) (edgeDirection (pack (sheet f).val f k) i.val) := by
  let l : Fin 3 := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩
  have h (u : Fin 3) : (corners3 (nominalLayout P N e f)).getD u.val (0,0)=
      trianglePoint (pack (sheet f).val f k) u.val := by
    rw [packed_triangle_corner hc f k hf hk u]
    rcases SectionI.Fib.CP.fin3 u with rfl|rfl|rfl <;> rfl
  change sub2 ((corners3 _).getD l.val (0,0)) ((corners3 _).getD i.val (0,0))=_
  rw [h l,h i]
  change sub2 _ _=scale2 (-1) (sub2 (trianglePoint _ i.val) (trianglePoint _ l.val))
  apply Prod.ext <;> unfold sub2 scale2 <;> grind

theorem normalize_signed_axis (u d : Q2) (hs : d=u ∨ d=scale2 (-1) u)
    (hn : (-d.2)≠0 ∨ d.1≠0) : ∃ t : Rat, t≠0 ∧ d=scale2 t (normalized u) := by
  have un : u.1≠0 ∨ u.2≠0 := by
    rcases hs with h|h
    · rw [h] at hn; grind
    · rw [h] at hn; simp only [scale2] at hn; grind
  have nz (a : Rat) (ha : a≠0) : 0<a.abs := by
    have hnon : 0≤a.abs := Rat.abs_nonneg
    have hn : a.abs≠0 := fun h => ha (Rat.abs_eq_zero_iff.mp h)
    grind
  have hm : 0<max u.1.abs u.2.abs := by
    rw [Rat.max_def]; split <;> rcases un with h|h <;> first | exact nz _ h | have := nz _ h; grind
  have hn' : normalization u≠0 := by unfold normalization; split <;> grind
  have inv := Rat.mul_inv_cancel (normalization u) hn'
  rcases hs with h|h <;> rw [h]
  · refine ⟨normalization u,hn',?_⟩
    apply Prod.ext <;> simp only [normalized,scale2,Rat.div_def,Rat.one_mul] <;> grind
  · refine ⟨-normalization u,by grind,?_⟩
    apply Prod.ext <;> simp only [normalized,scale2,Rat.div_def,Rat.one_mul] <;> grind

#print axioms normalize_signed_axis
end ConvexUnfolding.SectionK.ReliefPackets.Winding
