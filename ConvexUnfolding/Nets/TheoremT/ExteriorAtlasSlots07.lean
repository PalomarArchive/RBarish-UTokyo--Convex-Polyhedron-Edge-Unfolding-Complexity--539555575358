module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slots 3584 through 4095
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3584 : partCheck slotCheck 3584 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3648 : partCheck slotCheck 3648 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3712 : partCheck slotCheck 3712 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3776 : partCheck slotCheck 3776 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3840 : partCheck slotCheck 3840 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3904 : partCheck slotCheck 3904 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_3968 : partCheck slotCheck 3968 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4032 : partCheck slotCheck 4032 64=true := by decide +kernel

theorem slotCheck_from_3584 (i : Nat) (hlo : 3584≤i) (hhi : i<4096) : slotCheck i=true := by
  by_cases h0 : i<3648
  · exact partCheck_at _ _ _ slotCheck_chunk_3584 i (by omega) h0
  by_cases h1 : i<3712
  · exact partCheck_at _ _ _ slotCheck_chunk_3648 i (by omega) h1
  by_cases h2 : i<3776
  · exact partCheck_at _ _ _ slotCheck_chunk_3712 i (by omega) h2
  by_cases h3 : i<3840
  · exact partCheck_at _ _ _ slotCheck_chunk_3776 i (by omega) h3
  by_cases h4 : i<3904
  · exact partCheck_at _ _ _ slotCheck_chunk_3840 i (by omega) h4
  by_cases h5 : i<3968
  · exact partCheck_at _ _ _ slotCheck_chunk_3904 i (by omega) h5
  by_cases h6 : i<4032
  · exact partCheck_at _ _ _ slotCheck_chunk_3968 i (by omega) h6
  exact partCheck_at _ _ _ slotCheck_chunk_4032 i (by omega) hhi

#print axioms slotCheck_from_3584
end ConvexUnfolding.SectionK.ExteriorAtlas
