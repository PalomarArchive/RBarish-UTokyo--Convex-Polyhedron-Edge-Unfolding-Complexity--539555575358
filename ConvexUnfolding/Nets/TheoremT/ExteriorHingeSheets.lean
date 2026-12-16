module
public import ConvexUnfolding.Nets.TheoremT.ExteriorLowerAssembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual sheet codes on retained upper, lower, and rim hinges
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.ExteriorTest.UnionFind

theorem lower_part_of_path (N : Nat) (e : List Bool) (hd : decode N e=true)
    (part : List Nat) (hm : part∈lowerParts N e) (f g : Nat) (hf : f∈part) (hg : g∈lowerList)
    (hpath : Reach (Adj (selEdges N e lowerV)) f g) : g∈part := by
  obtain ⟨parts,hparts⟩ := X1H.lower_parts_some N e hd
  obtain ⟨rep,hr,hpg⟩ := X1H.parts_groups N e parts hparts
  rw [X1H.lowerParts_eq N e parts hparts,hpg] at hm
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hfl,he⟩ := List.mem_filter.mp hf
  have hb := X1H.sel_bounds N e lowerV (fun v h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
  have eq := ((uf_some_inv 1797 _ (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1⟩) rep hr).2
    f g ((X1H.mem_lowerList f).mp hfl).2 ((X1H.mem_lowerList g).mp hg).2).mpr hpath
  exact List.mem_filter.mpr ⟨hg,beq_iff_eq.mpr (eq.symm.trans (beq_iff_eq.mp he))⟩

theorem sheet_of_rim_face (N : Nat) (e : List Bool) (hd : decode N e=true)
    (j k : Nat) (hk : k<6) (h : OnLowerSheet N e (lowerRim N k) j) : j=k := by
  obtain ⟨hj,part,hm,hf,he⟩ := h
  obtain ⟨parts,hparts⟩ := X1H.lower_parts_some N e hd
  rw [X1H.lowerParts_eq N e parts hparts] at hm
  obtain ⟨b,hb,heb,hm'⟩ := X1H.partRim_found N e hd parts hparts part hm
  obtain ⟨v,_,_,hu⟩ := X1H.hD6_of_decode N e hd parts hparts part hm
  have hjb := X1H.rimEdge_inj j b hj hb (he.symm.trans heb)
  exact hjb.trans ((hu b hb hm').trans (hu k hk hf).symm)

theorem equal_sheets_of_path (N : Nat) (e : List Bool) (hd : decode N e=true) (f g j k : Nat)
    (hf : OnLowerSheet N e f j) (hg : OnLowerSheet N e g k)
    (hpath : Reach (Adj (selEdges N e lowerV)) f g) : j=k := by
  obtain ⟨hj,part,hm,hf',he⟩ := hf
  have h : Reach (Adj (selEdges N e lowerV)) f (lowerRim N k) := reach_trans hpath (lower_sheet_path N e hd g k hg)
  have hl := X1H.lowerRim_low N k hg.1
  have mem := lower_part_of_path N e hd part hm f _ hf' ((X1H.mem_lowerList _).mpr hl) h
  exact sheet_of_rim_face N e hd j k hg.1 ⟨hj,part,hm,mem,he⟩

theorem retained_sheet_cases (P : Nat → Q2) (N : Nat) (e : List Bool) (hd : decode N e=true)
    (sheet : Nat → Fin 7)
    (hs : ∀ f, f<1797 → ((sheet f).val=6 ↔ f<561) ∧ ((sheet f).val<6 → OnLowerSheet N e f (sheet f).val))
    (h : Nat × Nat × Nat × Nat) (hmem : h∈selectedHinges N e (layoutOf P N e)) :
    ∃ x, x<2697 ∧ bit e x=true ∧ isPortB (E0 x)=false ∧
      h=((I0 x).1,(I0 x).2,X1H.hingeLab N e (layoutOf P N e) x) ∧
      (((sheet h.1).val=6 ∧ (sheet h.2.1).val=6) ∨
       ((sheet h.1).val<6 ∧ sheet h.1=sheet h.2.1) ∨
       ((sheet h.1).val=6 ∧ (sheet h.2.1).val<6 ∧ E0 x=rimEdge (sheet h.2.1).val)) := by
  obtain ⟨x,hx,hb,hn,rfl⟩ := mem_selectedHinges N e _ h hmem
  refine ⟨x,hx,hb,hn,rfl,?_⟩
  let f := (I0 x).1
  let g := (I0 x).2
  obtain ⟨hf,_,hbound⟩ := inc_spec x hx
  rcases hbound with ⟨h,_⟩|⟨_,hfg,hg,_,_,hR⟩
  · exact False.elim (Bool.false_ne_true (hn ▸ h))
  change f<g at hfg
  have lo (q : Nat) (hq : q<1797) (hql : 561≤q) : (sheet q).val<6 := by
    have hi := (sheet q).isLt
    have hh := (hs q hq).1
    omega
  by_cases hgu : g<561
  · exact Or.inl ⟨(hs _ hf).1.mpr (by omega),(hs _ hg).1.mpr hgu⟩
  have hg' := lo g hg (by omega)
  have hgs := (hs g hg).2 hg'
  by_cases hfu : f<561
  · have hr : isRimB (E0 x)=true := by
      cases h : isRimB (E0 x) with
      | true => rfl
      | false =>
        have cases := hR h
        change g<561 ∨ 561≤f at cases
        omega
    obtain ⟨k,hk,he⟩ := List.any_eq_true.mp hr
    have hk' := List.mem_range.mp hk
    have eq : E0 x=rimEdge k := beq_iff_eq.mp he
    have erim := X1H.lowerRim_of N x k hx hn eq
    have hgs' : OnLowerSheet N e (lowerRim N k) (sheet g).val := erim ▸ hgs
    have same := sheet_of_rim_face N e hd (sheet g).val k hk' hgs'
    exact Or.inr (Or.inr ⟨(hs f hf).1.mpr hfu,hg',same ▸ eq⟩)
  · have hf' := lo f hf (by omega)
    have low (q : Nat) (hq : q<1797) (hh : ¬q<561) : lowerV q=true := by
      simp only [lowerV,Bool.and_eq_true,decide_eq_true_eq]; omega
    have edge := sel_of N e lowerV x hx hb hn (X1H.isPortIdx_of_nonport N x hn) (low f hf hfu) (low g hg hgu)
    have step : Adj (selEdges N e lowerV) f g := Or.inl edge
    have eq := equal_sheets_of_path N e hd f g _ _ ((hs f hf).2 hf') hgs (.step .refl step)
    exact Or.inr (Or.inl ⟨hf',Fin.ext eq⟩)

#print axioms retained_sheet_cases
end ConvexUnfolding.SectionK.ExteriorAtlas
