module
public import ConvexUnfolding.Nets.Unfoldings.UnionForest

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Forest bounds for restrictions of the full retained tree

The connectivity and exact edge count in the existing full-tree definition
give a successful union-find run. Disconnected restricted pieces lose a
second edge from their vertex budget.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionJ.Development.UnionForest

theorem full_union_run (n : Nat) (es : List (Nat × Nat))
    (he : ∀ p ∈ es, p.1<n ∧ p.2<n)
    (hcount : es.length+1=n) (hconn : ∀ v, v<n → Reach (Adj es) 0 v) :
    ∃ r, ufRun (List.range n) es=some r := by
  let s := qfRun (List.range n) es
  have hJ : J n s.1 es := by
    simpa only [List.nil_append] using qf_inv n es [] (List.range n) he (J_init n)
  have hn : 0<n := by omega
  have hc := qf_count n (List.range n) List.nodup_range (fun v hv => List.mem_range.mp hv)
    es [] (List.range n) (fun p hp => ⟨List.mem_range.mpr (he p hp).1,List.mem_range.mpr (he p hp).2⟩)
    (J_init n)
  rw [minima_range n (List.range n) (fun _ hv => List.mem_range.mp hv),List.length_range] at hc
  change (minima (ufFind s.1) (List.range n)).length + es.length=n+s.2 at hc
  have hmin : minima (ufFind s.1) (List.range n)=[0] := by
    have hpred : minima (ufFind s.1) (List.range n)=(List.range n).filter (· == 0) := by
      unfold minima
      apply List.filter_congr
      intro v hv
      apply Bool.eq_iff_iff.mpr
      rw [isMin_iff,beq_iff_eq]
      constructor
      · intro h
        apply Classical.byContradiction
        intro hne
        exact h 0 (List.mem_range.mpr hn) (by omega) ((hJ.2 0 v hn (List.mem_range.mp hv)).mpr
          (hconn v (List.mem_range.mp hv)))
      · rintro rfl w _ hw
        omega
    have hz : (List.range n).filter (· == 0)=[0] := by
      rw [List.filter_beq, List.nodup_iff_count_of_mem.mp List.nodup_range 0 (List.mem_range.mpr hn)]
      rfl
    rw [hpred,hz]
  rw [hmin] at hc
  have hs : s.2=0 := by simp only [List.length_cons,List.length_nil] at hc; omega
  refine ⟨s.1,?_⟩
  rw [uf_qf,if_pos hs]

theorem one_component_bound {n : Nat} (vs : List Nat) (es : List (Nat × Nat)) (r : List Nat)
    (hnd : vs.Nodup) (hv : ∀ v ∈ vs, v<n) (he : ∀ p ∈ es, p.1∈vs ∧ p.2∈vs)
    (hr : ufRun (List.range n) es=some r) {u : Nat} (hu : u∈vs) :
    es.length+1≤vs.length := by
  have hsum := run_count n vs es r hnd hv he hr
  obtain ⟨m,hm,hmMin,_⟩ := exists_min (ufFind r) vs n u (hv u hu) hu
  have hm' : m∈minima (ufFind r) vs := List.mem_filter.mpr ⟨hm,hmMin⟩
  have := List.length_pos_of_mem hm'
  omega

theorem disconnected_component_bound {n : Nat} (vs : List Nat) (es : List (Nat × Nat)) (r : List Nat)
    (hnd : vs.Nodup) (hv : ∀ v ∈ vs, v<n) (he : ∀ p ∈ es, p.1∈vs ∧ p.2∈vs)
    (hr : ufRun (List.range n) es=some r) {u v : Nat} (hu : u∈vs) (hw : v∈vs)
    (hnc : ¬Reach (Adj es) u v) : es.length+2≤vs.length := by
  have hsum := run_count n vs es r hnd hv he hr
  have hJ := uf_some_inv n es (fun p hp => ⟨hv _ (he p hp).1,hv _ (he p hp).2⟩) r hr
  obtain ⟨m,hm,hmMin,hmu⟩ := exists_min (ufFind r) vs n u (hv u hu) hu
  obtain ⟨k,hk,hkMin,hkv⟩ := exists_min (ufFind r) vs n v (hv v hw) hw
  have hne : m≠k := by rintro rfl; exact hnc ((hJ.2 u v (hv u hu) (hv v hw)).mp (hmu.symm.trans hkv))
  have hm' : m∈minima (ufFind r) vs := List.mem_filter.mpr ⟨hm,hmMin⟩
  have hk' : k∈minima (ufFind r) vs := List.mem_filter.mpr ⟨hk,hkMin⟩
  have hlen : 2≤(minima (ufFind r) vs).length := by
    cases hh : minima (ufFind r) vs with
    | nil => simp [hh] at hm'
    | cons a as =>
      cases as with
      | nil => simp [hh] at hm' hk'; exact False.elim (hne (hm'.trans hk'.symm))
      | cons b bs => simp
  omega

#print axioms full_union_run
#print axioms disconnected_component_bound
end ConvexUnfolding.SectionK.Saturation
