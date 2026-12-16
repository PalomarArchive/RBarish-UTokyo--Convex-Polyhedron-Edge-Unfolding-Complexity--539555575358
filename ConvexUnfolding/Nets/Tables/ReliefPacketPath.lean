module
public import ConvexUnfolding.Development.ConnectedDevelopment

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Additive propagation cost along a finite decoded component

A reachable value needs at most one new vertex at each increase of its
bound. Revisiting a vertex reuses the previous bound on its fixed value.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.ConnectedDevelopment

theorem finite_reach_bound (n r q : Nat) (edge : Nat → Nat → Prop) (B : Nat → Nat → Prop)
    (hr : r<n) (he : ∀ i j, edge i j → j<n)
    (h0 : B 1 r) (hm : ∀ k l i, k≤l → B k i → B l i)
    (hstep : ∀ k i j, B k i → edge i j → B (k+1) j)
    (hpath : Reach edge r q) : B n q := by
  have claim {z : Nat} (path : Reach edge r z) :
      ∃ l : List Nat, l.Nodup ∧ l⊆List.range n ∧ z∈l ∧ ∀ i∈l, B l.length i := by
    induction path with
    | refl => exact ⟨[r],by simp,fun i hi => List.mem_range.mpr ((List.mem_singleton.mp hi) ▸ hr),
        by simp,fun i hi => (List.mem_singleton.mp hi) ▸ h0⟩
    | @step i j _ hij ih =>
      obtain ⟨l,hn,hl,hi,hb⟩ := ih
      by_cases h : j∈l
      · exact ⟨l,hn,hl,h,hb⟩
      · refine ⟨j::l,List.nodup_cons.mpr ⟨h,hn⟩,?_,List.mem_cons_self,?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact List.mem_range.mpr (he i _ hij)
          · exact hl hv
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact hstep l.length i _ (hb i hi) hij
          · exact hm l.length (l.length+1) v (by omega) (hb v hv)
  obtain ⟨l,hn,hl,hq,hb⟩ := claim hpath
  exact hm l.length n q (by simpa only [List.length_range] using hn.length_le_of_subset hl) (hb q hq)

#print axioms finite_reach_bound
end ConvexUnfolding.SectionK.ReliefPackets
