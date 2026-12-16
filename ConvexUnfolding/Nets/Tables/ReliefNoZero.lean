module
public import ConvexUnfolding.Nets.Tables.ReliefConstantProof
public import ConvexUnfolding.Nets.Tables.ReliefEntryGap

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nonvanishing of every compiled polynomial on the actual layout
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)

theorem noZero_valid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) : NoZeroRow x :=
  Winding.noZero_of_entry_gaps Winding.certified_entry_gap x src hx

#print axioms noZero_valid
end ConvexUnfolding.SectionK.ReliefPackets
