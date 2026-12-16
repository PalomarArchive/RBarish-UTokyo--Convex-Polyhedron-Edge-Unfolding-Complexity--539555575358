module

public import ConvexUnfolding.Nets.PropW.TreeCert

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Forest restrictions and the exact size of each union-find component

The proofs are symbolic in the vertex and edge lists. A successful union-find
run remains successful after filtering edges. Every component of a successful
run has exactly one more vertex than retained edges. These facts discharge the
per-part count required by the open assembly view checker.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.UnionForest

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.PropW.TreeCert

def Refines (n : Nat) (a b : List Nat) : Prop :=
  ∀ u v, u<n → v<n → ufFind a u=ufFind a v → ufFind b u=ufFind b v

theorem join_length {a r : List Nat} {p : Nat × Nat} (h : ufJoin a p=some r) :
    r.length=a.length := by
  unfold ufJoin at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    rw [← h,List.length_map]

theorem join_find {a r : List Nat} {p : Nat × Nat} (h : ufJoin a p=some r)
    (u v : Nat) (hu : u<a.length) (hv : v<a.length) :
    (ufFind r u=ufFind r v ↔ ufFind a u=ufFind a v ∨
      (ufFind a u=ufFind a p.1 ∧ ufFind a v=ufFind a p.2) ∨
      (ufFind a u=ufFind a p.2 ∧ ufFind a v=ufFind a p.1)) := by
  unfold ufJoin at h
  split at h
  · simp at h
  · next hne =>
    simp only [Option.some.injEq] at h
    rw [← h,ufFind_map _ _ u hu,ufFind_map _ _ v hv,relabel_eq _ _ _ _ hne]

theorem refines_join_right {n : Nat} {a b r : List Nat} {p : Nat × Nat}
    (hb : b.length=n) (h : Refines n a b) (hj : ufJoin b p=some r) :
    Refines n a r := by
  intro u v hu hv he
  exact (join_find hj u v (by omega) (by omega)).mpr (Or.inl (h u v hu hv he))

theorem refines_join_both {n : Nat} {a b ar br : List Nat} {p : Nat × Nat}
    (ha : a.length=n) (hb : b.length=n) (hp : p.1<n ∧ p.2<n)
    (h : Refines n a b) (hja : ufJoin a p=some ar) (hjb : ufJoin b p=some br) :
    Refines n ar br := by
  intro u v hu hv he
  apply (join_find hjb u v (by omega) (by omega)).mpr
  rcases (join_find hja u v (by omega) (by omega)).mp he with he|⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl (h u v hu hv he)
  · exact Or.inr (Or.inl ⟨h u p.1 hu hp.1 h1,h v p.2 hv hp.2 h2⟩)
  · exact Or.inr (Or.inr ⟨h u p.2 hu hp.2 h1,h v p.1 hv hp.1 h2⟩)

theorem run_filter_refines (n : Nat) (keep : Nat × Nat → Bool) :
    ∀ (es : List (Nat × Nat)) (a b r : List Nat),
      (∀ p, p∈es → p.1<n ∧ p.2<n) → a.length=n → b.length=n →
      Refines n a b → ufRun b es=some r →
      ∃ ar, ufRun a (es.filter keep)=some ar ∧ ar.length=n ∧ Refines n ar r
  | [], a, b, r, _, ha, _, hR, hr => by
    simp only [ufRun,Option.some.injEq] at hr
    subst r
    exact ⟨a,rfl,ha,hR⟩
  | p::ps, a, b, r, hes, ha, hb, hR, hr => by
    have hp := hes p (by simp)
    have hps : ∀ q, q∈ps → q.1<n ∧ q.2<n := fun q hq => hes q (by simp [hq])
    cases hjb : ufJoin b p with
    | none => rw [ufRun_none ps hjb] at hr; simp at hr
    | some br =>
      rw [ufRun_some ps hjb] at hr
      have hbr : br.length=n := (join_length hjb).trans hb
      cases hk : keep p with
      | false =>
        obtain ⟨ar,har,hlen,hRef⟩ := run_filter_refines n keep ps a br r hps ha hbr
          (refines_join_right hb hR hjb) hr
        exact ⟨ar,by simpa only [List.filter_cons,hk,Bool.false_eq_true,ite_false] using har,hlen,hRef⟩
      | true =>
        cases hja : ufJoin a p with
        | none =>
          have he : ufFind a p.1=ufFind a p.2 := by
            unfold ufJoin at hja
            split at hja
            · assumption
            · simp at hja
          exact False.elim ((ufJoin_some_ne hjb) (hR p.1 p.2 hp.1 hp.2 he))
        | some ar =>
          obtain ⟨ar',har',hlen,hRef⟩ := run_filter_refines n keep ps ar br r hps
            ((join_length hja).trans ha) hbr (refines_join_both ha hb hp hR hja hjb) hr
          refine ⟨ar',?_,hlen,hRef⟩
          simpa only [List.filter_cons,hk,ite_true,ufRun_some _ hja] using har'

theorem run_filter_some (n : Nat) (es : List (Nat × Nat)) (keep : Nat × Nat → Bool)
    (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) (r : List Nat)
    (hr : ufRun (List.range n) es=some r) :
    ∃ ar, ufRun (List.range n) (es.filter keep)=some ar := by
  obtain ⟨ar,har,_,_⟩ := run_filter_refines n keep es (List.range n) (List.range n) r hes
    List.length_range List.length_range (fun _ _ _ _ h => h) hr
  exact ⟨ar,har⟩

theorem run_count (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) (r : List Nat)
    (hnd : Vl.Nodup) (hVl : ∀ v, v∈Vl → v<n)
    (hes : ∀ p, p∈es → p.1∈Vl ∧ p.2∈Vl)
    (hr : ufRun (List.range n) es=some r) :
    (minima (ufFind r) Vl).length+es.length=Vl.length := by
  have hc := qf_count n Vl hnd hVl es [] (List.range n) hes (J_init n)
  rw [minima_range n Vl hVl] at hc
  rw [uf_qf] at hr
  split at hr
  · next hz =>
    simp only [Option.some.injEq] at hr
    rw [hr,hz,Nat.add_zero] at hc
    exact hc
  · simp at hr

/-- The count premise of `ViewValid.wvalid_of_bridge`, for every successful part. -/
theorem part_count (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) (r : List Nat)
    (hnd : Vl.Nodup) (hVl : ∀ v, v∈Vl → v<n)
    (hes : ∀ p, p∈es → p.1∈Vl ∧ p.2∈Vl)
    (hr : ufRun (List.range n) es=some r) (part : List Nat) (hpart : part∈ufGroups Vl r) :
    (es.filter (fun p => part.contains p.1 && part.contains p.2)).length+1=part.length := by
  let keep := fun p : Nat × Nat => part.contains p.1 && part.contains p.2
  let ps := es.filter keep
  have hesn : ∀ p, p∈es → p.1<n ∧ p.2<n := fun p hp =>
    ⟨hVl _ (hes p hp).1,hVl _ (hes p hp).2⟩
  obtain ⟨r',hr'⟩ := run_filter_some n es keep hesn r hr
  have hJ := uf_some_inv n es hesn r hr
  obtain ⟨root,hroot,hshape⟩ := part_shape Vl r part hpart
  have hpV : ∀ v, v∈part → v∈Vl := by
    intro v hv
    rw [hshape] at hv
    exact (List.mem_filter.mp hv).1
  have hpnd : part.Nodup := by rw [hshape]; exact hnd.filter _
  have hpn : ∀ v, v∈part → v<n := fun v hv => hVl v (hpV v hv)
  have hrootp : root∈part := by rw [hshape]; simp [hroot]
  have hps : ∀ p, p∈ps → p.1∈part ∧ p.2∈part := by
    intro p hp
    have hh := (List.mem_filter.mp hp).2
    simpa only [keep,Bool.and_eq_true,List.contains_iff_mem] using hh
  have hJ' := uf_some_inv n ps (fun p hp => ⟨hpn _ (hps p hp).1,hpn _ (hps p hp).2⟩) r' hr'
  have hreach : ∀ u v, u∈part → v∈part → Reach (Adj ps) u v := by
    apply part_reach n Vl es r hJ hVl hes part hpart (Adj ps)
    intro a b ha hb hab
    rcases hab with hab|hab
    · left
      exact List.mem_filter.mpr ⟨hab,by simp only [keep,Bool.and_eq_true,List.contains_iff_mem]; exact ⟨ha,hb⟩⟩
    · right
      exact List.mem_filter.mpr ⟨hab,by simp only [keep,Bool.and_eq_true,List.contains_iff_mem]; exact ⟨hb,ha⟩⟩
  have hsame : ∀ u v, u∈part → v∈part → ufFind r' u=ufFind r' v := fun u v hu hv =>
    (hJ'.2 u v (hpn u hu) (hpn v hv)).mpr (hreach u v hu hv)
  obtain ⟨m,hm,_⟩ := minima_mem (ufFind r') part root hrootp
  have huniq : ∀ a, a∈minima (ufFind r') part → a=m := by
    intro a ha
    obtain ⟨haP,haMin⟩ := List.mem_filter.mp ha
    obtain ⟨hmP,hmMin⟩ := List.mem_filter.mp hm
    exact min_unique (ufFind r') part haP hmP haMin hmMin (hsame a m haP hmP)
  have hsing : minima (ufFind r') part=[m] := by
    apply List.Perm.eq_singleton
    have hmnd : (minima (ufFind r') part).Nodup := hpnd.filter _
    rw [List.perm_ext_iff_of_nodup hmnd (show [m].Nodup by simp)]
    intro a
    simp only [List.mem_singleton]
    exact ⟨huniq a,fun h => h ▸ hm⟩
  have hc := run_count n part ps r' hpnd hpn hps hr'
  rw [hsing,List.length_singleton] at hc
  change ps.length+1=part.length
  omega

end ConvexUnfolding.SectionJ.Development.UnionForest

#print axioms ConvexUnfolding.SectionJ.Development.UnionForest.run_filter_some
#print axioms ConvexUnfolding.SectionJ.Development.UnionForest.part_count
