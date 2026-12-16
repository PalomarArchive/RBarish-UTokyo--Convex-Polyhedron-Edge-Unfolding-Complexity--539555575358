module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel1600 : (List.range' 1600 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1616 : (List.range' 1616 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1632 : (List.range' 1632 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1648 : (List.range' 1648 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1664 : (List.range' 1664 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1680 : (List.range' 1680 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1696 : (List.range' 1696 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1712 : (List.range' 1712 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1728 : (List.range' 1728 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1744 : (List.range' 1744 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1760 : (List.range' 1760 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1776 : (List.range' 1776 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1792 : (List.range' 1792 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1808 : (List.range' 1808 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1824 : (List.range' 1824 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1840 : (List.range' 1840 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1856 : (List.range' 1856 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1872 : (List.range' 1872 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1888 : (List.range' 1888 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1904 : (List.range' 1904 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_1600 (i : Nat) (lo : 1600≤i) (hi : i<1920) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 1600 320).all velocityMatches=true :=
    (checked_append 1600 160 160 (checked_append 1600 80 80 (checked_append 1600 32 48 (checked_append 1600 16 16 vel1600 vel1616) (checked_append 1632 16 32 vel1632 (checked_append 1648 16 16 vel1648 vel1664))) (checked_append 1680 32 48 (checked_append 1680 16 16 vel1680 vel1696) (checked_append 1712 16 32 vel1712 (checked_append 1728 16 16 vel1728 vel1744)))) (checked_append 1760 80 80 (checked_append 1760 32 48 (checked_append 1760 16 16 vel1760 vel1776) (checked_append 1792 16 32 vel1792 (checked_append 1808 16 16 vel1808 vel1824))) (checked_append 1840 32 48 (checked_append 1840 16 16 vel1840 vel1856) (checked_append 1872 16 32 vel1872 (checked_append 1888 16 16 vel1888 vel1904)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
