module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasRank
public import ConvexUnfolding.Nets.TheoremT.ExteriorLowerAssembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Inclusive sheet and rank witness for the actual decoded face
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

theorem lower_sheet_rank (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (f : Nat) (hf : f<1797) (j : Fin 7) (h : OnLowerSheet N e f j.val) (k : Fin 3) :
    let w := Labels.labelAt (F0 f) k
    slotValid j.val w=true ∧ rankAt j.val w<4004 ∧
      tableCorner P N e f k=scaledPoint latticeDen (rankPoint (rankAt j.val w)) := by
  obtain ⟨hj,part,hpart,hfpart,hr⟩ := h
  have hl := (X1H.mem_lowerList _).mp (lowerParts_sub N e part hpart f hfpart)
  have hs := face_slot j f hf (by omega) k
  obtain ⟨hw,hrank⟩ := valid_rank j _ hs
  refine ⟨hs,hw,?_⟩
  rw [hrank,relative_image j _ (slot_label_bound hs),lower_table_corner P N e part hpart f hfpart k,
    literal_corner P N hP f hf k,hr]
  obtain ⟨h1,h2,h3,h4⟩ := literal_rims ⟨j.val,hj⟩
  change fpPt (rimEdge j.val).1=rayStart j.val at h1
  change fpPt (rimEdge j.val).2=rayEnd j.val at h2
  change (rimEdge j.val).1<285 at h3
  change (rimEdge j.val).2<285 at h4
  have pa := hP (rimEdge j.val).1 (by omega)
  have pb := hP (rimEdge j.val).2 (by omega)
  rw [sourceShift_small N _ h3,h1] at pa
  rw [sourceShift_small N _ h4,h2] at pb
  rw [pa,pb]
  change rimMap j.val _=imageQ j.val _
  simp only [imageQ,show j.val≠6 by omega,ite_false]

theorem table_corner_sheet_rank (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f : Nat) (hf : f<1797) :
    ∃ j : Fin 7, (j.val=6 ↔ f<561) ∧ (j.val<6 → OnLowerSheet N e f j.val) ∧
      ∀ k : Fin 3, let w := Labels.labelAt (F0 f) k
        slotValid j.val w=true ∧ rankAt j.val w<4004 ∧
        tableCorner P N e f k=scaledPoint latticeDen (rankPoint (rankAt j.val w)) := by
  by_cases hu : f<561
  · obtain ⟨j,h,_,hr⟩ := table_corner_rank P N e hP hd f hf
    exact ⟨j,h,fun hlt => False.elim (by have := h.mpr hu; omega),hr⟩
  · obtain ⟨part,hm,hf'⟩ := lowerParts_cover N e hd f ((X1H.mem_lowerList _).mpr ⟨by omega,hf⟩)
    obtain ⟨i,hi,hr⟩ := partRim_is_rim N part
    let j : Fin 7 := ⟨i,by omega⟩
    have hs : OnLowerSheet N e f j.val := ⟨hi,part,hm,hf',hr⟩
    exact ⟨j,by change i=6 ↔ f<561; omega,fun _ => hs,lower_sheet_rank P N e hP f hf j hs⟩

#print axioms table_corner_sheet_rank
end
end ConvexUnfolding.SectionK.ExteriorAtlas
