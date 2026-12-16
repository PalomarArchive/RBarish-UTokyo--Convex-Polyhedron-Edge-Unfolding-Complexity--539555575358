module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineData
public import ConvexUnfolding.Nets.Tables.ReliefBaseMatrices

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slopes of the fixed coarse reference and of its unscaled perturbation
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def gradBoxB (p : Q2) (s : Rat) := decide (-s≤p.1 ∧ p.1≤s ∧ -s≤p.2 ∧ p.2≤s)

def coarseSlopeCheck (q : Nat) :=
  let f := F0 q
  gradBoxB (gradient rawPoint coarseRaw f) 2 &&
  gradBoxB (gradient rawPoint tinyRaw f) (8/(2:Rat)^768)

def coarseSlopeRange (lo n : Nat) := (List.range' lo n).all coarseSlopeCheck

end ConvexUnfolding.SectionK.ReliefPackets
