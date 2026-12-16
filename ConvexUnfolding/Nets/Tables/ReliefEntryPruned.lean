module
public import ConvexUnfolding.Nets.Tables.ReliefLatticeComplete
public import ConvexUnfolding.Nets.Tables.ReliefLatticePruned
public import ConvexUnfolding.Nets.Tables.ReliefModularQuick

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A suffix-range check on the actual ordered winding coordinates
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap

def orderedAxes (axes : Array Lattice.Axis) (order : List Nat) : Array Lattice.Axis :=
  (order.map (Lattice.axisAt axes)).toArray

def cachedPrunedLattice (i : Nat) (axes : Array Lattice.Axis) (order : List Nat) (pivot : Nat) : Bool :=
  let row := RecordCache.entryRow i
  Lattice.checkWith Lattice.fastRangeCheck (orderedAxes axes order) pivot row.2.2 row.2.1
    ((row.1/2^900:Nat):Int)

theorem cached_pruned_gap (i : Nat) (axes : Array Lattice.Axis) (order : List Nat) (pivot : Nat)
    (h : cachedPrunedLattice i axes order pivot=true) : CachedGap i := by
  let row := RecordCache.entryRow i
  intro T hT r hr
  apply Lattice.solve_sound_with Lattice.fastRangeCheck _ (orderedAxes axes order) pivot
    row.2.2 row.2.1 r _ (T:Int) (Int.natCast_nonneg _) (by exact_mod_cast hT) hr h
  exact fun p e cs ok z hz t ht => Lattice.fast_range_sound p e cs z t ht hz ok

end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.cached_pruned_gap
