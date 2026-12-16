module

public import ConvexUnfolding.Nets.Unfoldings.UnionForest
public import ConvexUnfolding.Nets.Exterior.AsmRelabel
public import ConvexUnfolding.Nets.PropW.Program

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Two fixed assembly components for every decoded exterior

The existing decoded-forest theorem supplies the three exterior components.
Adding the three port leaves and the fixed source hinge joins exactly the
second and third exterior components. All proofs are symbolic in the mask.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.AssemblyGraph

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.PropW.TreeCert

theorem phi_one (q : Nat) : phiN 1 q=q := by
  unfold phiN
  split <;> (try split) <;> (try split) <;> omega

theorem local_end_one (i : Nat) (hi : i<2697) : localEnds i=extEnds 1 i := by
  have h := extEnds_local 1 (by decide) i hi
  simpa only [phi_one] using h.symm

theorem local_pairs_one (e : List Bool) :
    localPairs e=((List.range 2697).filter (fun i => bit e i)).map (extEnds 1)++[(0,1)] := by
  unfold localPairs
  apply congrArg (fun l => l++[(0,1)])
  apply List.map_congr_left
  intro i hi
  exact local_end_one i (List.mem_range.mp (List.mem_filter.mp hi).1)

theorem bit_range_count (e : List Bool) :
    ((List.range e.length).filter (fun i => bit e i)).length=e.count true := by
  have hmap : (List.range e.length).map (fun i => bit e i)=e := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map,List.getElem_range,bit,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2,Option.getD_some]
  have hc := congrArg (fun l : List Bool => l.count true) hmap
  have hb : (fun b : Bool => b==true)=(fun b => b) := by funext b; cases b <;> rfl
  simp only [List.count_eq_countP,hb] at hc
  rw [List.countP_map] at hc
  simpa only [Function.comp_def,List.countP_eq_length_filter,List.count_eq_countP,hb] using hc

theorem selected_adjacency (e : List Bool) (i u v : Nat) (hi : i<2697)
    (hb : bit e i=true) (hj : Joins (extEnds 1 i) u v) : Adj (localPairs e) u v := by
  have hm : extEnds 1 i∈localPairs e := by
    rw [local_pairs_one]
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hb⟩,rfl⟩
  rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩
  · left
    have he : extEnds 1 i=(u,v) := Prod.ext h1 h2
    rwa [← he]
  · right
    have he : extEnds 1 i=(v,u) := Prod.ext h1 h2
    rwa [← he]

theorem hinge_adjacency (e : List Bool) : Adj (localPairs e) 0 1 := by
  left
  simp [localPairs]

def rootLabel (comp : Nat → Nat) (q : Nat) : Nat :=
  if q<3 then (if q=2 then 2 else 0) else if comp q=0 then 2 else 0

theorem rootLabel_ext (comp : Nat → Nat) (q : Nat) (hq : 3≤q) :
    rootLabel comp q=if comp q=0 then 2 else 0 := by
  simp only [rootLabel,ite_eq_right_iff]
  omega

theorem rootLabel_le (comp : Nat → Nat) (q : Nat) : rootLabel comp q≤q := by
  unfold rootLabel
  split
  · split <;> omega
  · split <;> omega

theorem rootLabel_values (comp : Nat → Nat) (q : Nat) : rootLabel comp q=0 ∨ rootLabel comp q=2 := by
  unfold rootLabel
  split <;> split <;> simp

theorem portFace_rootLabel (comp : Nat → Nat) (c : Nat) (hc : c<3) :
    rootLabel comp (portFace 1 c)=if c=0 then 2 else 0 := by
  have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc' with rfl|rfl|rfl <;> simp [portFace,rootLabel]

theorem decoded_components (e : List Bool) (hd : decode 1 e=true) :
    ∃ L : Nat → Nat,
      L 0=0 ∧ L 1=0 ∧ L 2=2 ∧
      (∀ q, L q=0 ∨ L q=2) ∧ (∀ q, L q≤q) ∧
      (∀ p, p∈localPairs e → L p.1=L p.2) ∧
      (∀ q, q<1800 → Reach (Adj (localPairs e)) q (L q)) ∧
      (localPairs e).length=1798 := by
  obtain ⟨hlen,hports,hcount,comp,hconst,hcport,hreach⟩ := decode_sound (N:=1) (by decide) e hd
  have hf := frame_incidence 1 (by decide)
  have hpair : ∀ p, p∈localPairs e → rootLabel comp p.1=rootLabel comp p.2 := by
    intro p hp
    rw [local_pairs_one] at hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      obtain ⟨hin,hib⟩ := List.mem_filter.mp hi
      have hi' := List.mem_range.mp hin
      by_cases hport : ∃ c, c<3 ∧ i=port 1 c
      · obtain ⟨c,hc,rfl⟩ := hport
        have he := extEnds_port 1 c (by decide) hc
        have ho : (extEnds 1 (port 1 c)).2=portOuter 1 c := rfl
        have hfirst : (extEnds 1 (port 1 c)).1=portFace 1 c := congrArg Prod.fst he
        rw [hfirst,ho,portFace_rootLabel comp c hc,rootLabel_ext comp _ (hf.1 c hc).2.2.1,hcport c hc]
      · have hnp : ∀ c, c<3 → i≠port 1 c := fun c hc he => hport ⟨c,hc,he⟩
        have hb := hf.2 i hi' hnp
        rw [rootLabel_ext comp _ hb.1,rootLabel_ext comp _ hb.2.2.1,hconst i hi' hib hnp]
    · have he := List.mem_singleton.mp hp
      rw [he]
      rfl
  have hportReach : ∀ c, c<3 →
      Reach (Adj (localPairs e)) (if c=0 then 2 else 0) (portOuter 1 c) := by
    intro c hc
    have hpc := hf.1 c hc
    have hp := reach_single (selected_adjacency e (port 1 c) (portFace 1 c) (portOuter 1 c)
      hpc.1 (hports c hc) hpc.2.1)
    have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases hc' with rfl|rfl|rfl
    · simpa only [portFace,ite_true] using hp
    · have hz := reach_single (hinge_adjacency e)
      have hp' : Reach (Adj (localPairs e)) 1 (portOuter 1 1) := by simpa [portFace] using hp
      simpa only [ite_false,show ¬(1:Nat)=0 by decide] using reach_trans hz hp'
    · simpa [portFace] using hp
  have hr : ∀ q, q<1800 → Reach (Adj (localPairs e)) (rootLabel comp q) q := by
    intro q hq
    by_cases hsmall : q<3
    · have hcases : q=0 ∨ q=1 ∨ q=2 := by omega
      rcases hcases with rfl|rfl|rfl
      · exact .refl
      · exact reach_single (hinge_adjacency e)
      · exact .refl
    · have hq' : 3≤q := by omega
      obtain ⟨hc,hpath⟩ := hreach q hq' hq
      have hi : Reach (Adj (localPairs e)) (portOuter 1 (comp q)) q := by
        apply reach_mono (fun u v huv => ?_) hpath
        obtain ⟨i,hin,hbit,_,hj⟩ := huv
        exact selected_adjacency e i u v hin hbit hj
      rw [rootLabel_ext comp q hq']
      exact reach_trans (hportReach (comp q) hc) hi
  refine ⟨rootLabel comp,rfl,rfl,rfl,rootLabel_values comp,rootLabel_le comp,hpair,?_,?_⟩
  · intro q hq
    exact reach_symm (adj_symm _) (hr q hq)
  · rw [localPairs,List.length_append,List.length_map,List.length_singleton,← hlen,bit_range_count,hcount]

end ConvexUnfolding.SectionJ.Development.AssemblyGraph

#print axioms ConvexUnfolding.SectionJ.Development.AssemblyGraph.decoded_components
