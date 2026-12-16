module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPlacement
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasOrder

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact-rank identification for every decoded exterior corner
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

theorem valid_rank (j : Fin 7) (w : Nat) (h : slotValid j.val w=true) :
    rankAt j.val w<4004 ∧ rankPoint (rankAt j.val w)=footprintI j.val w := by
  have hw := slot_label_bound h
  exact rank_of_checked_slot _ _ hw h (slotCheck_all _ (by omega))

theorem equal_ranks (a b : Nat) (ha : a<4004) (hb : b<4004)
    (h : scaledPoint latticeDen (rankPoint a)=scaledPoint latticeDen (rankPoint b)) : a=b := by
  by_cases he : a=b
  · exact he
  rcases Nat.lt_or_gt_of_ne he with hlt|hlt
  · have hl := scaled_lex latticeDen lattice_pos _ _ (rank_strict pointCheck_all hlt hb)
    rw [h] at hl
    exact False.elim (lex_asymm hl hl)
  · have hl := scaled_lex latticeDen lattice_pos _ _ (rank_strict pointCheck_all hlt ha)
    rw [h] at hl
    exact False.elim (lex_asymm hl hl)

theorem table_corner_rank (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f : Nat) (hf : f<1797) :
    ∃ j : Fin 7, (j.val=6 ↔ f<561) ∧ (j.val≠5 ∨ f≠1256) ∧
      ∀ k : Fin 3, let w := Labels.labelAt (F0 f) k
        slotValid j.val w=true ∧ rankAt j.val w<4004 ∧
        tableCorner P N e f k=scaledPoint latticeDen (rankPoint (rankAt j.val w)) := by
  obtain ⟨j,hup,hex,hj⟩ := table_corner_placement P N e hP hd f hf
  refine ⟨j,hup,hex,?_⟩
  intro k
  obtain ⟨hv,hpt⟩ := hj k
  obtain ⟨hr,hlookup⟩ := valid_rank j _ hv
  exact ⟨hv,hr,hlookup.symm ▸ hpt⟩

#print axioms table_corner_rank
#print axioms equal_ranks
end
end ConvexUnfolding.SectionK.ExteriorAtlas
