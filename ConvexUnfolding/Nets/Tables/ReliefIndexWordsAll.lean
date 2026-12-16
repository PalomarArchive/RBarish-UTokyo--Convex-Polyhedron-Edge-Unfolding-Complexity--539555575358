module
public import ConvexUnfolding.Nets.Tables.ReliefIndexWordsBlock000
public import ConvexUnfolding.Nets.Tables.ReliefIndexWordsBlock001
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefindexwords_valid (a : Nat) (h : a<394) : indexWordsCheck a=true := by
  by_cases s200 : a<200
  ·
    exact checkRegionReliefIndexWords0 a (by omega) (by omega)
  ·
    exact checkRegionReliefIndexWords1 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
