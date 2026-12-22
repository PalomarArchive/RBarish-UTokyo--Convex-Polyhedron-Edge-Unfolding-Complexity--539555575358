module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootReach
public import ConvexUnfolding.Nets.Tables.BeforeD2RootEdgeCount
public import ConvexUnfolding.Nets.Tables.BeforeD2RootConnected
public import ConvexUnfolding.Nets.Fibers.BadEdge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The literal cut graph of an accepted body mask is a tree

All 901 fixed vertices connect through literal fixed edges. Every source
vertex has its own edge to root 0. Cut reachability across mesh edges therefore
connects all 901+N vertices. Route cardinality leaves 900+N cut labels, so
there is no alternative cut path across a deleted cut edge.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.MaskAdapter ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

theorem actual_cut_connected (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x = some src) (mask : W) (hck : check (Labels.mesh x) mask = true) :
    ∀ v, v < 901 + srcN x → Reach (Kmask (srcN x) mask) 0 v := by
  let N := srcN x
  exact literal_cut_connected N mask (cut_reach_edge_ends x src hp mask hck) Fib.BE.srcEdge_x0

private def cutPairs : List (Nat × Nat) → List Bool → List (Nat × Nat)
  | e::es, false::bs => e :: cutPairs es bs
  | _::es, true::bs => cutPairs es bs
  | _, _ => []

private theorem cutPairs_count (es : List (Nat × Nat)) (bs : List Bool) (hlen : es.length = bs.length) :
    (cutPairs es bs).length + bs.count true = bs.length := by
  induction es generalizing bs with
  | nil => cases bs <;> simp_all [cutPairs]
  | cons e es ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h := ih bs hlen
      cases b <;> simp [cutPairs, List.count_cons] <;> omega

private theorem cutPairs_mem (es : List (Nat × Nat)) (bs : List Bool) (hlen : es.length = bs.length)
    (k : Nat) (hk : k < es.length) (hb : bs.getD k false = false) :
    es.getD k (0,0) ∈ cutPairs es bs := by
  induction es generalizing bs k with
  | nil => simp at hk
  | cons e es ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases k with
      | zero =>
        have hb' : b = false := hb
        rw [hb']
        exact List.mem_cons_self
      | succ k =>
        have h := ih bs hlen k (by simpa using hk) hb
        cases b with
        | false => exact List.mem_cons_of_mem _ h
        | true => exact h

/-- Removing a literal cut edge separates both of its endpoints. -/
theorem actual_cut_edge_acyclic (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x = some src) (mask : W) (hck : check (Labels.mesh x) mask = true)
    (c y : Nat) (hpar : Kmask (srcN x) mask c y) : ¬ Desc (Kmask (srcN x) mask) c y y := by
  let N := srcN x
  let es := cutPairs (fullLabels N) mask
  have hr := H1Cert.Acyc.routeValid_of_check hck
  have hlay := Labels.realizes_layout x src hp
  have hE : (Labels.mesh x).edges.length = 2697 + 3*N := hlay.2.1
  have hF : (Labels.mesh x).faces.length = 2*N+1+1797 := hlay.1
  have hlen : (fullLabels N).length = mask.length := by rw [hr.1, hE, fullLabels_length]
  have hmem : ∀ u v, Kmask N mask u v → (min u v,max u v) ∈ es := by
    rintro u v ⟨k, hk, hlabel, hb⟩
    rw [← hlabel]
    exact cutPairs_mem _ _ hlen k hk hb
  have hcnt := cutPairs_count _ _ hlen
  have htrue := hr.2.2.2.2.2.1
  have hmask := hr.1.trans hE
  have form : es.length + 1 = 901 + N := by
    change es.length + mask.count true = mask.length at hcnt
    omega
  exact cut_edge_separates_of_count es (901+N) (Kmask N mask) hmem
    (actual_cut_connected x src hp mask hck) form c y hpar

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.actual_cut_edge_acyclic
