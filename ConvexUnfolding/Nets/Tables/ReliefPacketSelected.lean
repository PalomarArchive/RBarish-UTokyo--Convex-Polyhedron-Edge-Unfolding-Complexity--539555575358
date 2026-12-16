module
public import ConvexUnfolding.Nets.Tables.ReliefPacketGap
public import ConvexUnfolding.Nets.Tables.ReliefPacketStateBound

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The selector gap at any emitted row with a nonzero evaluation

The zero branch is exactly a zero diagonal polynomial. This separates the
remaining geometry of rejected zero rows from all strict certificate rows.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionB.FiniteSchedule (rowGapExponent)
open ConvexUnfolding.SectionC.DyadicBounds (radius radius_pos)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem selected_gap_of_nonzero (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o o' : Output) (ho : Con.preliminary x=some o) (ho' : Con.reference coeffHeight x=some o')
    (e : W) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r)
    (hne : rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≠0) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) :=
  selected_gap_at_value x src hx (stateRowBound_valid x src hx)
    ((diagonalForm_iff_noCross x).mpr (noCross_valid x src hx)) o o' ho ho' e he hd hel f g r hr hne

#print axioms selected_gap_of_nonzero
end ConvexUnfolding.SectionK.ReliefPackets
