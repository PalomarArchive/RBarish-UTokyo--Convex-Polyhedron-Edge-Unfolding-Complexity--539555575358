module
public import ConvexUnfolding.Nets.Fibers.ReachTools

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Edge deletion in a connected graph with one fewer edge than vertices

Each unification can erase at most one of the original vertex names. A list
of edges that connects all n vertices therefore has length at least n-1.
When equality holds, deletion of any listed edge separates its endpoints.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools

private def names : List (Nat × Nat) → Nat → Nat
  | [], v => v
  | (a,b)::es, v => if names es v = names es b then names es a else names es v

private def replacedNames : List (Nat × Nat) → List Nat
  | [] => []
  | (_,b)::es => names es b :: replacedNames es

private theorem replaced_length (es : List (Nat × Nat)) : (replacedNames es).length = es.length := by
  induction es with
  | nil => rfl
  | cons p es ih => simpa [replacedNames] using ih

private theorem names_fixed (es : List (Nat × Nat)) (v : Nat) (h : v ∉ replacedNames es) :
    names es v = v := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    simp only [replacedNames, List.mem_cons, not_or] at h
    simp [names, ih h.2, h.1]

private theorem names_edge (es : List (Nat × Nat)) (a b : Nat) (h : (a,b) ∈ es) :
    names es a = names es b := by
  induction es with
  | nil => simp at h
  | cons p es ih =>
    rcases List.mem_cons.mp h with h | h
    · subst p
      simp [names]
    · simp only [names, ih h]

private theorem names_bound (es : List (Nat × Nat)) (n : Nat)
    (h : ∀ i, i < n → names es 0 = names es i) : n ≤ es.length + 1 := by
  have hs : List.range n ⊆ names es 0 :: replacedNames es := by
    intro i hi
    by_cases hr : i ∈ replacedNames es
    · exact List.mem_cons_of_mem _ hr
    · have ha := (h i (List.mem_range.mp hi)).trans (names_fixed es i hr)
      exact List.mem_cons.mpr (Or.inl ha.symm)
  simpa only [List.length_range, List.length_cons, replaced_length] using
    List.nodup_range.length_le_of_subset hs

/-- Connectivity of any duplicate-free vertex list requires one fewer edge
than vertices, irrespective of the numbering of the vertices. -/
theorem cut_component_size_le (es : List (Nat × Nat)) (vertices : List Nat)
    (K : Nat → Nat → Prop) (root : Nat) (hn : vertices.Nodup)
    (hm : ∀ u v, K u v → (min u v, max u v) ∈ es)
    (hc : ∀ v ∈ vertices, Reach K root v) : vertices.length ≤ es.length + 1 := by
  have stable : ∀ u v, K u v → names es u = names es v := by
    intro u v h
    have eqn := names_edge es _ _ (hm u v h)
    rcases Nat.le_total u v with h | h
    · rwa [Nat.min_eq_left h, Nat.max_eq_right h] at eqn
    · rw [Nat.min_eq_right h, Nat.max_eq_left h] at eqn
      exact eqn.symm
  have sub : vertices ⊆ names es root :: replacedNames es := by
    intro v hv
    by_cases h : v ∈ replacedNames es
    · exact List.mem_cons_of_mem _ h
    · have eql := (reach_label _ stable (hc v hv)).trans (names_fixed es v h)
      exact List.mem_cons.mpr (Or.inl eql.symm)
  simpa only [List.length_cons, replaced_length] using hn.length_le_of_subset sub

private theorem sorted_same_pair (u v a b : Nat)
    (h : (min u v, max u v) = (min a b, max a b)) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [] at h0 h1
  omega

/-- Apply to the list of cut labels and the cut adjacency relation. -/
theorem cut_edge_separates_of_count (es : List (Nat × Nat)) (n : Nat)
    (K : Nat → Nat → Prop)
    (hmem : ∀ u v, K u v → (min u v, max u v) ∈ es)
    (hconn : ∀ v, v < n → Reach K 0 v) (hcount : es.length + 1 = n)
    (a b : Nat) (he : K a b) :
    ¬ Reach (fun u v => K u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) a b := by
  intro path
  let e := (min a b, max a b)
  let rest := es.erase e
  have safe : ∀ u v, K u v → ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
      names rest u = names rest v := by
    intro u v huv hn
    have hne : (min u v, max u v) ≠ e := fun h => hn (sorted_same_pair u v a b h)
    have hrem : (min u v, max u v) ∈ rest := (List.mem_erase_of_ne hne).mpr (hmem u v huv)
    have eqn := names_edge rest _ _ hrem
    rcases Nat.le_total u v with huv | hvu
    · rwa [Nat.min_eq_left huv, Nat.max_eq_right huv] at eqn
    · rw [Nat.min_eq_right hvu, Nat.max_eq_left hvu] at eqn
      exact eqn.symm
  have join := reach_label (names rest) (fun u v h => safe u v h.1 h.2) path
  have preserve : ∀ u v, K u v → names rest u = names rest v := by
    intro u v huv
    by_cases hx : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact join
      · exact join.symm
    · exact safe u v huv hx
  have hsize := names_bound rest n (fun i hi => reach_label _ preserve (hconn i hi))
  have hshort : rest.length = es.length - 1 := List.length_erase_of_mem (hmem a b he)
  have hpos := List.length_pos_of_mem (hmem a b he)
  omega

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.cut_edge_separates_of_count
