module

public import ConvexUnfolding.Nets.Tables.CoverSource

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Literal subterm coverage backwards through the paired history

Parent points are copied into the children and each parent normal coordinate
occurs literally in a child normal. Thus any subterm-closed property of the
terminal coordinates holds for every historical birth template. The keyed
statement follows from the existing exact lookup association and fresh
allocation theorem.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionC
open DividedDifference (Expr)
open ExprSafety (E3)
open LiteralStellarBirth (EFacet birthPoint side0 side1 side2)
open StellarHistoryJet (Birth)
open HistoryPlan (Labels)
open CyclicHistory (Turn rotate cycle)
open PairedHistory (Cell)
open KeyedInterpreter (State Operation readFacet)
open LookupAssociation (Frame PointDomain)
open LabelTopology (Simple Distinct)

def SubtermClosed (P : Expr → Prop) : Prop :=
  ∀ {e q}, ESub e q → P q → P e

def FacetCovered (P : Expr → Prop) (f : EFacet) : Prop :=
  ∀ e, e∈faceCoords f → P e

theorem faceCoords_rotate (r : Turn) (f : EFacet) (e : Expr) :
    e∈faceCoords (rotate r f) ↔ e∈faceCoords f := by
  cases r <;> simp only [rotate,cycle,faceCoords,List.mem_append] <;> grind only

theorem facetCovered_rotate (P : Expr → Prop) (r : Turn) (f : EFacet) :
    FacetCovered P (rotate r f) ↔ FacetCovered P f := by
  constructor
  · intro h e he
    exact h e ((faceCoords_rotate r f e).mpr he)
  · intro h e he
    exact h e ((faceCoords_rotate r f e).mp he)

theorem parent_normal_sub (f : EFacet) (b : Birth) (e : Expr)
    (he : e∈pointCoords f.normal) :
    ∃ q, q∈pointCoords (side0 f b).normal ∧ ESub e q := by
  simp only [pointCoords,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact ⟨(side0 f b).normal.x,by simp [pointCoords],
      esub_mul_l (esub_add_l (esub_mul_r (esub_refl _)))⟩
  · exact ⟨(side0 f b).normal.y,by simp [pointCoords],
      esub_mul_l (esub_add_l (esub_mul_r (esub_refl _)))⟩
  · exact ⟨(side0 f b).normal.z,by simp [pointCoords],
      esub_mul_l (esub_add_l (esub_mul_r (esub_refl _)))⟩

theorem parent_coord_sub_children (t : Labels) (v : Nat) (f : EFacet) (b : Birth)
    (e : Expr) (he : e∈faceCoords f) :
    ∃ c, c∈PairedHistory.children t v f b ∧ ∃ q, q∈faceCoords c.facet ∧ ESub e q := by
  simp only [faceCoords,List.mem_append] at he
  rcases he with ((he|he)|he)|he
  · refine ⟨⟨(t.2.2,t.1,v),⟨f.p2,f.p0,birthPoint f b,(side1 f b).normal⟩⟩,
      by simp [PairedHistory.children],e,?_,esub_refl _⟩
    simp [faceCoords,he]
  · refine ⟨⟨(t.2.1,t.2.2,v),⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩⟩,
      by simp [PairedHistory.children],e,?_,esub_refl _⟩
    simp [faceCoords,he]
  · refine ⟨⟨(t.2.1,t.2.2,v),⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩⟩,
      by simp [PairedHistory.children],e,?_,esub_refl _⟩
    simp [faceCoords,he]
  · obtain ⟨q,hq,hsub⟩ := parent_normal_sub f b e he
    exact ⟨⟨(t.2.1,t.2.2,v),⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩⟩,
      by simp [PairedHistory.children],q,normal_mem_faceCoords _ hq,hsub⟩

theorem children_cover_parent (P : Expr → Prop) (hP : SubtermClosed P)
    (t : Labels) (v : Nat) (f : EFacet) (b : Birth)
    (hc : ∀ c, c∈PairedHistory.children t v f b → FacetCovered P c.facet) :
    FacetCovered P f := by
  intro e he
  obtain ⟨c,hc',q,hq,hsub⟩ := parent_coord_sub_children t v f b e he
  exact hP hsub (hc c hc' q hq)

theorem paired_step_backward (P : Expr → Prop) (hP : SubtermClosed P)
    (cs out : List Cell) (o : Operation) (hr : PairedHistory.step cs o=some out)
    (hout : ∀ c, c∈out → FacetCovered P c.facet) :
    ∀ c, c∈cs → FacetCovered P c.facet := by
  unfold PairedHistory.step at hr
  obtain ⟨parent,hget,hr⟩ := Option.bind_eq_some_iff.mp hr
  split at hr
  next he =>
    cases Option.some.inj hr
    have hp : FacetCovered P parent.facet := by
      apply (facetCovered_rotate P o.address.turn parent.facet).mp
      exact children_cover_parent P hP _ _ _ _
        (fun c hc => hout c (List.mem_append_left _ (List.mem_append_right _ hc)))
    have hpartition : cs=cs.take o.address.facetIndex++parent::cs.drop (o.address.facetIndex+1) := by
      calc
        cs=cs.take (o.address.facetIndex+1)++cs.drop (o.address.facetIndex+1) :=
          (List.take_append_drop _ _).symm
        _ = _ := by rw [List.take_add_one,hget]; simp only [Option.toList_some,List.append_assoc,List.singleton_append]
    intro c hc
    rw [hpartition] at hc
    rcases List.mem_append.mp hc with hc|hc
    · exact hout c (List.mem_append_left _ (List.mem_append_left _ hc))
    · rcases List.mem_cons.mp hc with rfl|hc
      · exact hp
      · exact hout c (List.mem_append_right _ hc)
  next => contradiction

theorem paired_history_backward (P : Expr → Prop) (hP : SubtermClosed P) :
    ∀ (os : List Operation) (cs out : List Cell), PairedHistory.history cs os=some out →
      (∀ c, c∈out → FacetCovered P c.facet) → ∀ c, c∈cs → FacetCovered P c.facet := by
  intro os
  induction os with
  | nil =>
    intro cs out hr hout
    cases Option.some.inj hr
    exact hout
  | cons o os ih =>
    intro cs out hr hout
    unfold PairedHistory.history at hr
    obtain ⟨mid,hm,hr⟩ := Option.bind_eq_some_iff.mp hr
    exact paired_step_backward P hP cs mid o hm (ih mid out hr hout)

theorem birth_templates_mem_children (t : Labels) (v : Nat) (f : EFacet) (b : Birth)
    (e : Expr) (he : e∈(birthTemplates b).map (fun u => u.subst (facetSlots f))) :
    ∃ c, c∈PairedHistory.children t v f b ∧ e∈faceCoords c.facet := by
  rw [birthTemplates_subst] at he
  let c0 : Cell := ⟨(t.2.1,t.2.2,v),⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩⟩
  let c1 : Cell := ⟨(t.2.2,t.1,v),⟨f.p2,f.p0,birthPoint f b,(side1 f b).normal⟩⟩
  let c2 : Cell := ⟨(t.1,t.2.1,v),⟨f.p0,f.p1,birthPoint f b,(side2 f b).normal⟩⟩
  have h0 : c0∈PairedHistory.children t v f b := by simp [PairedHistory.children,c0]
  have h1 : c1∈PairedHistory.children t v f b := by simp [PairedHistory.children,c1]
  have h2 : c2∈PairedHistory.children t v f b := by simp [PairedHistory.children,c2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨c0,h0,p2_mem_faceCoords _ (by simp [c0,pointCoords])⟩
  · exact ⟨c0,h0,p2_mem_faceCoords _ (by simp [c0,pointCoords])⟩
  · exact ⟨c0,h0,p2_mem_faceCoords _ (by simp [c0,pointCoords])⟩
  · exact ⟨c0,h0,normal_mem_faceCoords _ (by simp [c0,pointCoords])⟩
  · exact ⟨c0,h0,normal_mem_faceCoords _ (by simp [c0,pointCoords])⟩
  · exact ⟨c0,h0,normal_mem_faceCoords _ (by simp [c0,pointCoords])⟩
  · exact ⟨c1,h1,normal_mem_faceCoords _ (by simp [c1,pointCoords])⟩
  · exact ⟨c1,h1,normal_mem_faceCoords _ (by simp [c1,pointCoords])⟩
  · exact ⟨c1,h1,normal_mem_faceCoords _ (by simp [c1,pointCoords])⟩
  · exact ⟨c2,h2,normal_mem_faceCoords _ (by simp [c2,pointCoords])⟩
  · exact ⟨c2,h2,normal_mem_faceCoords _ (by simp [c2,pointCoords])⟩
  · exact ⟨c2,h2,normal_mem_faceCoords _ (by simp [c2,pointCoords])⟩

theorem relief_sub_birth (f : EFacet) (b : Birth) :
    ESub (.const b.relief) (birthPoint f b).z :=
  esub_add_r (esub_mul_l (esub_refl _))

def KeyedCov (P : Expr → Prop) : State → List Operation → Prop
  | _,[] => True
  | st,o::os =>
      (∀ f, readFacet st o.address.parent=some f →
        P (.const o.birth.relief) ∧
          ∀ t, t∈birthTemplates o.birth → P (t.subst (facetSlots f))) ∧
      ∀ st', KeyedInterpreter.step st o=some st' → KeyedCov P st' os

theorem keyedCov_of_paired (P : Expr → Prop) (hP : SubtermClosed P) :
    ∀ (os : List Operation) (state : State) (cs out : List Cell) (seen : List Nat),
      Frame state cs → Simple cs → Distinct cs → PointDomain state seen →
      (seen++os.map (fun o => o.address.vertex)).Nodup →
      PairedHistory.history cs os=some out →
      (∀ c, c∈out → FacetCovered P c.facet) → KeyedCov P state os := by
  intro os
  induction os with
  | nil => intros; trivial
  | cons o os ih =>
    intro state cs out seen hf hs hu hd ha ho hout
    unfold PairedHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have ha' : (seen++o.address.vertex::os.map (fun o => o.address.vertex)).Nodup := ha
    have hvnot : o.address.vertex∉seen := by
      intro hv
      have hcross := (List.pairwise_append.mp ha').2.2
      exact hcross o.address.vertex hv o.address.vertex (by simp) rfl
    have hvnone := (hd o.address.vertex).mpr hvnot
    obtain ⟨next,hn,hf',hs',hu'⟩ :=
      LookupAssociation.step_refines state cs mid o hf hs hu hvnone hm
    have hd' := LookupAssociation.step_domain state next o seen hn hd
    have hat : ((seen++[o.address.vertex])++os.map (fun o => o.address.vertex)).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha'
    have hmid := paired_history_backward P hP os mid out ho hout
    have hm' := hm
    unfold PairedHistory.step at hm'
    obtain ⟨c,hget,hm'⟩ := Option.bind_eq_some_iff.mp hm'
    split at hm'
    next he =>
      have hread : readFacet state o.address.parent=some (rotate o.address.turn c.facet) := by
        rw [← he]
        exact DictionaryAlgebra.readFacet_rotates state c.labels c.facet o.address.turn hf.1
          (hf.2 c (List.mem_of_getElem? hget))
      have hchild : ∀ d, d∈PairedHistory.children o.address.parent o.address.vertex
          (rotate o.address.turn c.facet) o.birth → FacetCovered P d.facet := by
        intro d hd
        cases Option.some.inj hm'
        exact hmid d (List.mem_append_left _ (List.mem_append_right _ hd))
      refine ⟨?_,?_⟩
      · intro f hr
        have hef : f=rotate o.address.turn c.facet := Option.some.inj (hr.symm.trans hread)
        subst hef
        refine ⟨?_,?_⟩
        · apply hP (relief_sub_birth (rotate o.address.turn c.facet) o.birth)
          exact hchild ⟨(o.address.parent.2.1,o.address.parent.2.2,o.address.vertex),
            ⟨(rotate o.address.turn c.facet).p1,(rotate o.address.turn c.facet).p2,
              birthPoint (rotate o.address.turn c.facet) o.birth,
              (side0 (rotate o.address.turn c.facet) o.birth).normal⟩⟩
            (by simp [PairedHistory.children]) _
            (p2_mem_faceCoords _ (by simp [pointCoords]))
        · intro t ht
          obtain ⟨d,hd,he⟩ := birth_templates_mem_children o.address.parent o.address.vertex _ o.birth
            (t.subst (facetSlots _)) (List.mem_map_of_mem ht)
          exact hchild d hd _ he
      · intro st' hst'
        have e : st'=next := Option.some.inj (hst'.symm.trans hn)
        subst e
        exact ih st' mid out (seen++[o.address.vertex]) hf' hs' hu' hd' hat ho hout
    next => contradiction

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.keyedCov_of_paired
