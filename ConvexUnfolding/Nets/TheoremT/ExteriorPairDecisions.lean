module

public import ConvexUnfolding.Nets.TheoremT.ExteriorRowDecisions
public import ConvexUnfolding.Nets.TheoremT.ExteriorX1Structural

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Eligibility and the exact failure cases of a decoded X1 test
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorX1

open Lean.Grind Std ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem contact_membership (P : Nat → Q2) (N : Nat) (e : W) (c : Nat × Nat × Contact)
    (hc : c∈stateContacts P N e) :
    c.1<1797 ∧ c.2.1<1797 ∧ inBOf N e c.1=false ∧ inBOf N e c.2.1=true ∧
      c.2.2=classifyPair (layoutTri P N e c.1) (layoutTri P N e c.2.1) := by
  obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hf,ha⟩ := List.mem_filter.mp hf
  obtain ⟨hg,hb⟩ := List.mem_filter.mp hg
  exact ⟨List.mem_range.mp hf,List.mem_range.mp hg,by simpa only [Bool.not_eq_true'] using ha,hb,rfl⟩

theorem ineligible_overlap (P : Nat → Q2) (N : Nat) (e : W) (he : ¬Eligible P N e) :
    ∃ f g, f<1797 ∧ g<1797 ∧ inBOf N e f=false ∧ inBOf N e g=true ∧
      classifyPair (layoutTri P N e f) (layoutTri P N e g)=.overlap := by
  unfold Eligible at he
  have h : (stateContacts P N e).any (fun c => isOverlap c.2.2)=true := by
    cases hh : (stateContacts P N e).any (fun c => isOverlap c.2.2) <;> simp_all
  obtain ⟨c,hc,ho⟩ := List.any_eq_true.mp h
  obtain ⟨hf,hg,ha,hb,heq⟩ := contact_membership P N e c hc
  have classify (z : Contact) (hh : isOverlap z=true) : z=.overlap := by
    cases z <;> first | rfl | exact False.elim (Bool.false_ne_true hh)
  have eq := classify c.2.2 ho
  exact ⟨c.1,c.2.1,hf,hg,ha,hb,heq.symm.trans eq⟩

theorem accepted_pair (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (h : x1Of P H nu O N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (ha : inBOf N e f=false) (hb : inBOf N e g=true) :
    acceptFirstOrder (classifyPair (layoutTri P N e f) (layoutTri P N e g)) (rowValue P H nu O N e f g)=true := by
  rw [decoded_pair_test P H nu O N hN e hP hd] at h
  have hh := List.all_eq_true.mp h f (List.mem_range.mpr hf)
  rw [ha,Bool.false_or] at hh
  have h' := List.all_eq_true.mp hh g (List.mem_range.mpr hg)
  simpa only [hb,Bool.not_true,Bool.false_or] using h'

theorem accepted_eligible (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (h : x1Of P H nu O N e=true) : Eligible P N e := by
  apply Classical.byContradiction
  intro he
  obtain ⟨f,g,hf,hg,ha,hb,ho⟩ := ineligible_overlap P N e he
  have hp := accepted_pair P H nu O N hN e hP hd h f g hf hg ha hb
  have he : acceptFirstOrder .overlap (rowValue P H nu O N e f g)=true := ho ▸ hp
  exact Bool.false_ne_true he

theorem accepted_row_nonzero (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (h : x1Of P H nu O N e=true) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    rowValue P H nu O N e f g r≠0 := by
  obtain ⟨c,hc,rfl,rfl,hm⟩ := hr
  obtain ⟨hf,hg,ha,hb,heq⟩ := contact_membership P N e c hc
  have hp := accepted_pair P H nu O N hN e hP hd h _ _ hf hg ha hb
  rw [←heq] at hp
  cases hct : c.2.2 with
  | point R =>
    rw [hct] at hp hm
    exact ((accepted_point_iff _ _).mp hp).1 r hm
  | edge R =>
    rw [hct] at hp hm
    exact Rat.ne_of_gt ((accepted_edge_iff _ _).mp hp r hm)
  | disjoint | overlap | unexpected => rw [hct] at hm; cases hm

#print axioms accepted_row_nonzero
end ConvexUnfolding.SectionK.ExteriorX1
