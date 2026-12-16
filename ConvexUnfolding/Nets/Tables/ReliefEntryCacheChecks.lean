module
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
public import ConvexUnfolding.Nets.Tables.ReliefModularGap
public import ConvexUnfolding.Nets.Tables.ReliefLatticeCheck

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact gap checks for the cached integer contact coefficients
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap

def CachedGap (i : Nat) : Prop :=
  let row := RecordCache.entryRow i
  ∀ T : Nat, 1≤T → ∀ r, Reach row.2.2 row.2.1 r → separated ((row.1/2^900:Nat):Int) (r.1*(T:Int)+r.2)

def cachedModular (i : Nat) (hints : List Modular.Hint) :=
  let row := RecordCache.entryRow i
  Modular.verify hints row.2.2 row.2.1 ((row.1/2^900:Nat):Int)

def cachedLattice (i : Nat) (axes : Array Lattice.Axis) (pivot : Nat) :=
  let row := RecordCache.entryRow i
  Lattice.solve axes pivot row.2.2 row.2.1 ((row.1/2^900:Nat):Int)

theorem cached_modular_gap (i : Nat) (hints : List Modular.Hint) (h : cachedModular i hints=true) : CachedGap i := by
  let row := RecordCache.entryRow i
  intro T hT r hr
  exact Modular.verify_sound hints row.2.2 row.2.1 r ((row.1/2^900:Nat):Int) (T:Int)
    (Int.natCast_nonneg _) (by exact_mod_cast hT) hr h

theorem cached_lattice_gap (i : Nat) (axes : Array Lattice.Axis) (pivot : Nat) (h : cachedLattice i axes pivot=true) : CachedGap i := by
  let row := RecordCache.entryRow i
  intro T hT r hr
  exact Lattice.solve_sound axes pivot row.2.2 row.2.1 r ((row.1/2^900:Nat):Int) (T:Int)
    (Int.natCast_nonneg _) (by exact_mod_cast hT) hr h

#print axioms cached_lattice_gap
end ConvexUnfolding.SectionK.ReliefPackets.Winding
