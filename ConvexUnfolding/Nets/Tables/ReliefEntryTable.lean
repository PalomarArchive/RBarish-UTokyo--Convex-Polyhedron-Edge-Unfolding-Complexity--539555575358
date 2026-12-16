module
public import ConvexUnfolding.Nets.Tables.ReliefEntryIndexed
public import ConvexUnfolding.Nets.Tables.ReliefDistanceSharing
public import ConvexUnfolding.Nets.Tables.ReliefEntryPruned

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite tables of integer separation certificates for contact representatives
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryTable
open ConvexUnfolding.SectionK.WindingGap

structure Band where
  anchor : Nat
  pivot : Nat
  n : Nat
  values : Pair
deriving Inhabited

def validBand (b : Band) : Bool :=
  decide (distanceFacts b.anchor b.pivot b.n=b.values)

inductive Method where
  | distance (pivot n : Nat)
  | band (idx : Nat)
  | modular (hints : List Modular.Hint)
  | lattice (axes : Array Lattice.Axis) (order : List Nat) (pivot : Nat)
deriving Inhabited

def validMethod (i : Nat) (bands : Array Band) : Method → Bool
  | .distance p n => cachedDistance i p n
  | .band k =>
    let b := bands[k]?.getD default
    decide (k<bands.size) && (decide (i=b.anchor) || decide (bandKey i=bandKey b.anchor)) &&
      checkBaseDistance i b.n b.values
  | .modular hs => cachedQuickModular i hs
  | .lattice axes order pivot => cachedPrunedLattice i axes order pivot

theorem method_gap (i : Nat) (bands : Array Band)
    (checked : ∀ k, k<bands.size → validBand (bands[k]?.getD default)=true)
    (m : Method) (ok : validMethod i bands m=true) : CachedGap i := by
  cases m with
  | distance p n => exact cached_distance_gap _ _ _ ok
  | modular hs => exact cached_quick_gap _ _ ok
  | lattice axes order pivot => exact cached_pruned_gap _ _ _ _ ok
  | band k =>
    let b := bands[k]?.getD default
    simp only [validMethod,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have hv : distanceFacts b.anchor b.pivot b.n=b.values := of_decide_eq_true (checked k ok.1.1)
    apply cached_gap_of_distance_facts i b.pivot b.n b.values _ ok.2
    have hkey : bandKey i=bandKey b.anchor := ok.1.2.elim (fun h => congrArg bandKey h) id
    exact (distance_facts_same i b.anchor _ _ hkey).trans hv

def allPassed (base : Nat) (anchors : Array Nat) (plans : Array Method) (bands : Array Band) : Bool :=
  (List.range bands.size).all (fun k => validBand (bands[k]?.getD default)) &&
  (List.range anchors.size).all (fun k => validMethod (base+(anchors[k]?.getD 0))
    bands (plans[k]?.getD default))

theorem block_gap (base width word : Nat) (anchors : Array Nat) (plans : Array Method) (bands : Array Band)
    (keys : indexedKeys base width word anchors=true) (ok : allPassed base anchors plans bands=true)
    (i : Nat) (lo : base≤i) (hi : i<base+width) : CachedGap i := by
  apply indexed_gap base width word anchors keys _ i lo hi
  intro k hk
  simp only [allPassed,Bool.and_eq_true] at ok
  obtain ⟨bandsOK,plansOK⟩ := ok
  exact method_gap _ bands (fun j hj => List.all_eq_true.mp bandsOK j (List.mem_range.mpr hj))
    (plans[k]?.getD default) (List.all_eq_true.mp plansOK k (List.mem_range.mpr hk))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryTable
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryTable.block_gap
