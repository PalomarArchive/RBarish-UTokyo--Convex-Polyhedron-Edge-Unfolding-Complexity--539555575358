module

public import ConvexUnfolding.Nets.Heights.Retained
public import ConvexUnfolding.Nets.Heights.RowCompiler

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Distinct assemblies never share a lower reflection sheet

Decode D6 assigns a unique lower rim face to each lower group. Any two
members on the same sheet are connected through this face even in the
lower graph, and consequently have the same global assembly test.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

def OnLowerSheet (N : Nat) (e : List Bool) (f j : Nat) : Prop :=
  j<6 ∧ ∃ part∈lowerParts N e, f∈part ∧ partRim N part=rimEdge j

theorem lower_part_path (N : Nat) (e : List Bool) (hd : decode N e=true)
    (part : List Nat) (hm : part∈lowerParts N e) (f g : Nat) (hf : f∈part) (hg : g∈part) :
    Reach (Adj (selEdges N e lowerV)) f g := by
  obtain ⟨parts,hparts⟩ := X1H.lower_parts_some N e hd
  obtain ⟨rep,hr,hpg⟩ := X1H.parts_groups N e parts hparts
  rw [X1H.lowerParts_eq N e parts hparts,hpg] at hm
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hfl,he⟩ := List.mem_filter.mp hf
  obtain ⟨hgl,he'⟩ := List.mem_filter.mp hg
  have hlt : ∀ v, lowerV v=true → v<1797 := fun _ h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hb := X1H.sel_bounds N e lowerV hlt
  apply ((uf_some_inv 1797 _ (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1⟩) rep hr).2
    f g ((X1H.mem_lowerList f).mp hfl).2 ((X1H.mem_lowerList g).mp hgl).2).mp
  exact (beq_iff_eq.mp he).trans (beq_iff_eq.mp he').symm

theorem lower_sheet_path (N : Nat) (e : List Bool) (hd : decode N e=true)
    (f j : Nat) (h : OnLowerSheet N e f j) : Reach (Adj (selEdges N e lowerV)) f (lowerRim N j) := by
  obtain ⟨hj,part,hm,hf,he⟩ := h
  obtain ⟨parts,hparts⟩ := X1H.lower_parts_some N e hd
  have hm' := (X1H.lowerParts_eq N e parts hparts) ▸ hm
  obtain ⟨a,ha,hpart,hrim⟩ := X1H.partRim_found N e hd parts hparts part hm'
  obtain rfl : a=j := X1H.rimEdge_inj a j ha hj (hpart.symm.trans he)
  exact lower_part_path N e hd part hm f _ hf hrim

theorem inBOf_path (N : Nat) (e : List Bool) (hd : decode N e=true)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (hr : Reach (Adj (selEdges N e allV)) f g) :
    inBOf N e f=inBOf N e g := by
  obtain ⟨rep,hh⟩ := decode_D7 N e hd
  have hb := X1H.sel_bounds N e allV (fun _ h => by simpa only [allV,decide_eq_true_eq] using h)
  have equ := ((uf_some_inv 1797 _ (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1⟩) rep hh).2 f g hf hg).mpr hr
  have hmem (w : Nat) (hw : w<1797) : w∈allList := List.mem_filter.mpr ⟨List.mem_range.mpr hw,decide_eq_true hw⟩
  have hparts := (partIdx_eq_iff allList rep f g (hmem f hf) (hmem g hg)).mpr equ
  simp only [inBOf,ufTreeParts,hh,Option.map_some,Option.getD_some,hparts]

theorem inBOf_lower_path (N : Nat) (e : List Bool) (hd : decode N e=true)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (hr : Reach (Adj (selEdges N e lowerV)) f g) :
    inBOf N e f=inBOf N e g := by
  apply inBOf_path N e hd f g hf hg
  have inc (p : Nat × Nat) (hp : p∈selEdges N e lowerV) : p∈selEdges N e allV := by
    obtain ⟨z,hz,hb,hn,hpi,rfl,hf,hg⟩ := sel_nonport N e lowerV p hp
    exact sel_of N e allV z hz hb hn hpi (Bool.and_eq_true_iff.mp hf).2 (Bool.and_eq_true_iff.mp hg).2
  exact reach_mono (fun u v hh => hh.imp (inc _) (inc _)) hr

theorem same_lower_sheet_assembly (N : Nat) (e : List Bool) (hd : decode N e=true)
    (f g j : Nat) (hf : f<1797) (hg : g<1797) (hfs : OnLowerSheet N e f j) (hgs : OnLowerSheet N e g j) :
    inBOf N e f=inBOf N e g := by
  have hj := (X1H.lowerRim_low N j hfs.1).2
  exact (inBOf_lower_path N e hd f _ hf hj (lower_sheet_path N e hd f j hfs)).trans
    (inBOf_lower_path N e hd g _ hg hj (lower_sheet_path N e hd g j hgs)).symm

#print axioms same_lower_sheet_assembly
end ConvexUnfolding.SectionK.ExteriorAtlas
