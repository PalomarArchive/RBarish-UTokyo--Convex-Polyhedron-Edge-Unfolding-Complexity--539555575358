module
public import ConvexUnfolding.Nets.Tables.SaturationForest
public import ConvexUnfolding.Nets.Unfoldings.AssemblyGraph

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-edge bound from the actual full retained-tree predicate

The successful union-find run follows from the full-tree count and
connectivity. Its source prefix is therefore a forest, even before D1.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionJ.Development.AssemblyGraph (bit_range_count)

def selectedPairs (w : List Bool) (ends : Nat → Nat × Nat) : List (Nat × Nat) :=
  ((List.range w.length).filter (bit w)).map ends

theorem selectedPairs_length (w : List Bool) (ends : Nat → Nat × Nat) :
    (selectedPairs w ends).length=w.count true := by
  rw [selectedPairs,List.length_map,bit_range_count]

theorem selectedPairs_mem (w : List Bool) (ends : Nat → Nat × Nat) (p : Nat × Nat) :
    p∈selectedPairs w ends ↔ ∃i, i<w.length ∧ bit w i=true ∧ ends i=p := by
  simp only [selectedPairs,List.mem_map,List.mem_filter,List.mem_range]
  grind

theorem adj_of_selected {w : List Bool} {ends : Nat → Nat × Nat} {i u v : Nat}
    (hi : i<w.length) (hb : bit w i=true) (hj : Joins (ends i) u v) :
    Adj (selectedPairs w ends) u v := by
  have hm := (selectedPairs_mem w ends _).mpr ⟨i,hi,hb,rfl⟩
  rcases hj with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl (by simpa only [←h,←k,Prod.eta] using hm)
  · exact Or.inr (by simpa only [←h,←k,Prod.eta] using hm)

theorem full_ext_inside (N : Nat) (hN : 1≤N) (i : Nat) (hi : i<2697) :
    (extEnds N i).1 < 2*N+1+1797 ∧ (extEnds N i).2 < 2*N+1+1797 := by
  have frame := frame_incidence N hN
  by_cases hp : ∃ c, c<3 ∧ i=port N c
  · obtain ⟨c,hc,rfl⟩ := hp
    obtain ⟨_,hj,_,hb⟩ := frame.1 c hc
    have ha : portFace N c < 2*N+1+1797 := by
      unfold portFace
      split <;> (try split) <;> omega
    rcases hj with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> omega
  · have h := frame.2 i hi (fun c hci he => hp ⟨c,hci,he⟩)
    exact ⟨h.2.1,h.2.2.2⟩

def sourceEnds (N j : Nat) : Nat × Nat := patchEnds N (j/3) (j%3)

theorem source_inside (N j : Nat) (hj : j<3*N) :
    (sourceEnds N j).1≤2*N ∧ (sourceEnds N j).2≤2*N := by
  unfold sourceEnds
  rw [patchEnds_explicit _ _ _ (by omega)]
  split <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem full_union_of_retained (N : Nat) (hN : 1≤N) (s e : List Bool)
    (hs : s.length=3*N) (he : e.length=2697)
    (ht : FullTree N 1797 2697 (extEnds N) e s) :
    ∃ r, ufRun (List.range (2*N+1+1797))
      (selectedPairs s (sourceEnds N) ++ selectedPairs e (extEnds N)) = some r := by
  let A := selectedPairs s (sourceEnds N)
  let B := selectedPairs e (extEnds N)
  have ha (p : Nat × Nat) (hp : p∈A) : p.1≤2*N ∧ p.2≤2*N := by
    obtain ⟨i,hi,_,rfl⟩ := (selectedPairs_mem _ _ _).mp hp
    exact source_inside N i (by omega)
  have hb (p : Nat × Nat) (hp : p∈B) : p.1<2*N+1+1797 ∧ p.2<2*N+1+1797 := by
    obtain ⟨i,hi,_,rfl⟩ := (selectedPairs_mem _ _ _).mp hp
    exact full_ext_inside N hN i (by omega)
  apply full_union_run
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · have := ha p h; omega
    · exact hb p h
  · rw [List.length_append,selectedPairs_length,selectedPairs_length]
    have := ht.1
    omega
  · intro v hv
    apply reach_mono _ (ht.2 v hv)
    intro u v huv
    rcases huv with ⟨i,hi,hbit,hj⟩|⟨i,k,hi,hk,hbit,hj⟩
    · have h := adj_of_selected (w:=e) (ends:=extEnds N) (by omega : i<e.length) hbit hj
      rcases h with hl|hr
      · exact Or.inl (List.mem_append_right _ hl)
      · exact Or.inr (List.mem_append_right _ hr)
    · have hsj : sourceEnds N (3*i+k)=patchEnds N i k := by
        unfold sourceEnds
        rw [show (3*i+k)/3=i by omega, show (3*i+k)%3=k by omega]
      rw [←hsj] at hj
      have h := adj_of_selected (w:=s) (ends:=sourceEnds N) (by omega : 3*i+k<s.length) hbit hj
      rcases h with hl|hr
      · exact Or.inl (List.mem_append_left _ hl)
      · exact Or.inr (List.mem_append_left _ hr)

theorem success_of_prefix (a b : List (Nat × Nat)) (q r : List Nat)
    (hr : ufRun q (a++b)=some r) : ∃ t, ufRun q a=some t := by
  induction a generalizing q with
  | nil => exact ⟨q,rfl⟩
  | cons p ps ih =>
    cases hj : ufJoin q p with
    | none => simp [ufRun,hj] at hr
    | some q' =>
      obtain ⟨t,ht⟩ := ih q' (by simpa [ufRun,hj] using hr)
      exact ⟨t,by simpa only [ufRun_some ps hj] using ht⟩

theorem source_count_le_of_fullTree (N : Nat) (hN : 1≤N) (s e : List Bool)
    (hs : s.length=3*N) (he : e.length=2697)
    (ht : FullTree N 1797 2697 (extEnds N) e s) : s.count true ≤ 2*N := by
  obtain ⟨r,hr⟩ := full_union_of_retained N hN s e hs he ht
  obtain ⟨t,ht'⟩ := success_of_prefix _ _ _ _ hr
  have h := one_component_bound (List.range (2*N+1)) _ t List.nodup_range
    (fun v hv => by have := List.mem_range.mp hv; omega)
    (by intro p hp
        obtain ⟨i,hi,_,rfl⟩ := (selectedPairs_mem _ _ _).mp hp
        have h := source_inside N i (by omega)
        exact ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩)
    ht' (u:=0) (List.mem_range.mpr (by omega))
  rw [selectedPairs_length,List.length_range] at h
  omega

#print axioms source_count_le_of_fullTree
end ConvexUnfolding.SectionK.Saturation
