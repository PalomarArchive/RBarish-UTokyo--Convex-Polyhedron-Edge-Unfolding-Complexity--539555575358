module
public import ConvexUnfolding.Nets.Heights.LocaliseData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The faces touched by each stellar relief

Every upper face touching a support vertex belongs to that birth's affine
region. The test uses only the two fixed incidence masks and the 561
fixed upper triangles.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI.Ext

def packetFace (S M : Nat) (f : Nat × Nat × Nat) : Bool :=
  !(M.testBit f.1 || M.testBit f.2.1 || M.testBit f.2.2) ||
    (S.testBit f.1 && S.testBit f.2.1 && S.testBit f.2.2)

def packetChecks (lo n : Nat) : Bool :=
  (List.range' lo n).all fun j => upperLit.all (packetFace (regM.getD j 0) (spM.getD j 0))

set_option maxRecDepth 10000 in
private theorem check_0 : packetChecks 0 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_17 : packetChecks 17 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_34 : packetChecks 34 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_51 : packetChecks 51 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_68 : packetChecks 68 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_85 : packetChecks 85 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_102 : packetChecks 102 17=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem check_119 : packetChecks 119 17=true := by decide +kernel

theorem packet_face_ok (j : Nat) (hj : j<136) (f : Nat × Nat × Nat) (hf : f∈upperLit) :
    packetFace (regM.getD j 0) (spM.getD j 0) f=true := by
  have useChunk (a : Nat) (hc : packetChecks a 17=true) (hl : a≤j) (hu : j<a+17) :=
    List.all_eq_true.mp (List.all_eq_true.mp hc j (List.mem_range'_1.mpr ⟨hl,hu⟩)) f hf
  by_cases h0 : j<17
  · exact useChunk 0 check_0 (by omega) h0
  by_cases h17 : j<34
  · exact useChunk 17 check_17 (by omega) h17
  by_cases h34 : j<51
  · exact useChunk 34 check_34 (by omega) h34
  by_cases h51 : j<68
  · exact useChunk 51 check_51 (by omega) h51
  by_cases h68 : j<85
  · exact useChunk 68 check_68 (by omega) h68
  by_cases h85 : j<102
  · exact useChunk 85 check_85 (by omega) h85
  by_cases h102 : j<119
  · exact useChunk 102 check_102 (by omega) h102
  exact useChunk 119 check_119 (by omega) hj

private theorem supportBounds :
    (List.range 136).all (fun j => decide (spM.getD j 0 < 2^148) &&
      (List.range 10).all (fun v => !(spM.getD j 0).testBit v))=true := by decide +kernel

theorem support_off (j : Nat) (hj : j<136) (v : Nat) (hv : v<10 ∨ 148≤v) :
    (spM.getD j 0).testBit v=false := by
  have hm := List.all_eq_true.mp supportBounds j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at hm
  rcases hv with h|h
  · exact hm.2 v h
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm.1 (Nat.pow_le_pow_right (by decide) h))

#print axioms packet_face_ok
#print axioms support_off
end ConvexUnfolding.SectionK.ReliefPackets
