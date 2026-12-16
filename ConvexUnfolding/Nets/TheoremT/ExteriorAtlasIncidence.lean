module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasRank

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Decoded exterior corner and open-edge incidence
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open Lean.Grind ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

theorem exceptional_edge_lower (f : Nat) (hf : f<1797) (hl : 561≤f)
    (he : hasEdge (F0 f) (7,8)=true) : f=1256 := by
  have h276 : E0 276=(7,8) := by decide +kernel
  have hI : I0 276=(282,1256) := by decide +kernel
  obtain ⟨z,hz,hed,hi⟩ := face_spec f hf _ he
  obtain rfl : z=276 := E0_inj hz (by decide) (hed.trans h276.symm)
  rw [hI] at hi
  change 282=f ∨ 1256=f at hi
  omega

theorem label_edge (t : Nat × Nat × Nat) (k l : Fin 3) (hne : k≠l) :
    hasEdge t (edgeOf (Labels.labelAt t k) (Labels.labelAt t l))=true := by
  rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl <;>
    rcases SectionI.Fib.CP.fin3 l with rfl|rfl|rfl
  all_goals first | exact False.elim (hne rfl) | skip
  all_goals simp [hasEdge_iff,faceEdges,Labels.labelAt,edgeOf,Nat.min_comm,Nat.max_comm]

theorem segmentCheck_swap (a b : Nat) : segmentCheck a b=segmentCheck b a := by
  unfold segmentCheck
  rw [Nat.min_comm a b,Nat.max_comm a b]

theorem segmentCheck_of_edge (j : Fin 7) (f : Nat) (hf : f<1797)
    (hj : j.val=6 ↔ f<561) (hex : j.val≠5 ∨ f≠1256)
    (a b : Nat) (ha : slotValid j.val a=true) (hb : slotValid j.val b=true)
    (hedge : hasEdge (F0 f) (edgeOf a b)=true)
    (hc : ∀ z, z<2697 → edgeCheck j.val z=true) :
    segmentCheck (rankAt j.val a) (rankAt j.val b)=true := by
  obtain ⟨z,hz,hE,_⟩ := face_spec f hf _ hedge
  have he := hc z hz
  unfold edgeCheck at he
  rw [lkE,hE] at he
  have hx : ¬(j.val=5 ∧ edgeOf a b=(7,8)) := by
    rintro ⟨hfive,h78⟩
    have hl : 561≤f := by
      have ne : j.val≠6 := by omega
      have := fun h => ne (hj.mpr h)
      omega
    rw [h78] at hedge
    have heq := exceptional_edge_lower f hf hl hedge
    rcases hex with h|h <;> contradiction
  have hx' : (j.val==5 && edgeOf a b==(7,8))=false := by
    cases h : (j.val==5 && edgeOf a b==(7,8)) <;> simp_all [Bool.and_eq_true,beq_iff_eq]
  dsimp only at he
  rw [hx',Bool.not_false] at he
  by_cases h : a≤b
  · simp only [edgeOf,Nat.min_eq_left h,Nat.max_eq_right h,ha,hb,Bool.true_and,ite_true] at he
    exact he
  · have h' : b≤a := by omega
    simp only [edgeOf,Nat.min_eq_right h',Nat.max_eq_left h',ha,hb,Bool.true_and,ite_true] at he
    rw [segmentCheck_swap]
    exact he

theorem reverse_between (a b : Rat × Rat) (t : Rat) : betweenPt a b t=betweenPt b a (1-t) := by
  apply Prod.ext <;> unfold betweenPt <;> grind

theorem actual_open_segment (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (k l p : Fin 3) (hne : tableCorner P N e f k≠tableCorner P N e f l)
    (hc : ∀ j : Fin 7, ∀ z, z<2697 → edgeCheck j.val z=true)
    (t : Rat) (ht : 0<t) (ht' : t<1) :
    tableCorner P N e g p≠betweenPt (tableCorner P N e f k) (tableCorner P N e f l) t := by
  obtain ⟨j,hj,hex,hfpos⟩ := table_corner_rank P N e hP hd f hf
  obtain ⟨j',_,_,hgpos⟩ := table_corner_rank P N e hP hd g hg
  obtain ⟨hA,ha,rA⟩ := hfpos k
  obtain ⟨hB,hb,rB⟩ := hfpos l
  obtain ⟨_,hp,rP⟩ := hgpos p
  have hkl : k≠l := fun he => hne (he ▸ rfl)
  have hh := segmentCheck_of_edge j f hf hj hex _ _ hA hB (label_edge _ _ _ hkl) (hc j)
  rw [rA,rB] at hne
  rw [rP,rA,rB]
  have hr : rankAt j.val (Labels.labelAt (F0 f) k)≠rankAt j.val (Labels.labelAt (F0 f) l) :=
    fun he => hne (he ▸ rfl)
  rcases Nat.lt_or_gt_of_ne hr with h|h
  · exact open_segment_excluded latticeDen lattice_pos pointCheck_all _ _ _ ha hb hp h hh t ht ht'
  · rw [reverse_between]
    rw [segmentCheck_swap] at hh
    exact open_segment_excluded latticeDen lattice_pos pointCheck_all _ _ _ hb ha hp h hh (1-t)
      (by grind) (by grind)

#print axioms actual_open_segment
end
end ConvexUnfolding.SectionK.ExteriorAtlas
