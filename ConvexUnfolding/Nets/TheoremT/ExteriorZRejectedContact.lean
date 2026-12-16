module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZClassifierRegular
public import ConvexUnfolding.Nets.TheoremT.ExteriorPairDecisions

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Eligible-state U(a) failures split into three exact row cases
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorX1

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionK.ExteriorSAT

theorem eligible_rejection_cases (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (hel : Eligible P N e) (hbad : x1Of P H nu O N e=false) :
    ∃ f g, f<1797 ∧ g<1797 ∧ inBOf N e f=false ∧ inBOf N e g=true ∧
      let cl := classifyPair (layoutTri P N e f) (layoutTri P N e g)
      let a := rowValue P H nu O N e f g
      (∃ r, IsRow P N e f g r ∧ a r=0) ∨
      (∃ R, cl=.point R ∧ ∀r∈R, a r<0) ∨
      (∃ R, cl=.edge R ∧ ∃r∈R, a r<0) := by
  obtain ⟨f,hf,ha,g,hg,hb,hr⟩ := rejected_pair P H nu O N hN e hP hd hbad
  refine ⟨f,g,hf,hg,ha,hb,?_⟩
  let cl := classifyPair (layoutTri P N e f) (layoutTri P N e g)
  let a := rowValue P H nu O N e f g
  change acceptFirstOrder cl a=false at hr
  change (∃ r, IsRow P N e f g r ∧ a r=0) ∨ (∃R, cl=.point R ∧ _) ∨ (∃R, cl=.edge R ∧ _)
  have toRow (r : Row) (hm : r∈contactRows cl) : IsRow P N e f g r :=
    cross_pair_row P N e f g r hf hg ha hb hm
  cases he : cl with
  | disjoint => exact False.elim (Bool.noConfusion (show acceptFirstOrder .disjoint a=false from he ▸ hr))
  | unexpected => exact False.elim (decoded_classifier_regular P N e hP hd f g hf hg he)
  | overlap =>
    have hm : (f,g,cl)∈stateContacts P N e := cross_pair_contact P N e f g hf hg ha hb
    have hh : (stateContacts P N e).any (fun c => isOverlap c.2.2)=true :=
      List.any_eq_true.mpr ⟨(f,g,cl),hm,by simp [he,isOverlap]⟩
    unfold Eligible at hel
    exact False.elim (Bool.false_ne_true (hel.symm.trans hh))
  | point R =>
    rw [he] at hr
    rcases (rejected_point_iff _ _).mp hr with ⟨r,hm,hz⟩|hn
    · exact Or.inl ⟨r,toRow r (by simpa only [he,contactRows] using hm),hz⟩
    · exact Or.inr (Or.inl ⟨R,rfl,hn⟩)
  | edge R =>
    rw [he] at hr
    obtain ⟨r,hm,hle⟩ := (rejected_edge_iff _ _).mp hr
    by_cases hz : a r=0
    · exact Or.inl ⟨r,toRow r (by simpa only [he,contactRows] using hm),hz⟩
    · exact Or.inr (Or.inr ⟨R,rfl,r,hm,by grind⟩)

#print axioms eligible_rejection_cases
end ConvexUnfolding.SectionK.ExteriorX1
