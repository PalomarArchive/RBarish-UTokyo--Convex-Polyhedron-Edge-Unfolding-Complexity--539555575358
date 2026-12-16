module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 1172 through 2072
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1172 : partCheck (edgeCheck 0) 1172 8=true :=
  grouped_part 0 1172 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1180 : partCheck (edgeCheck 0) 1180 48=true :=
  grouped_part 0 1180 48 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1228 : partCheck (edgeCheck 0) 1228 161=true :=
  grouped_part 0 1228 161 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1389 : partCheck (edgeCheck 0) 1389 139=true :=
  grouped_part 0 1389 139 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1528 : partCheck (edgeCheck 0) 1528 172=true :=
  grouped_part 0 1528 172 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1700 : partCheck (edgeCheck 0) 1700 57=true :=
  grouped_part 0 1700 57 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1757 : partCheck (edgeCheck 0) 1757 157=true :=
  grouped_part 0 1757 157 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1914 : partCheck (edgeCheck 0) 1914 159=true :=
  grouped_part 0 1914 159 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_8 (z : Nat) (hlo : 1172≤z) (hhi : z<2073) : edgeCheck 0 z=true := by
  by_cases h0 : z<1180
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1172 z (by omega) h0
  by_cases h1 : z<1228
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1180 z (by omega) h1
  by_cases h2 : z<1389
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1228 z (by omega) h2
  by_cases h3 : z<1528
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1389 z (by omega) h3
  by_cases h4 : z<1700
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1528 z (by omega) h4
  by_cases h5 : z<1757
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1700 z (by omega) h5
  by_cases h6 : z<1914
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1757 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_1914 z (by omega) hhi

#print axioms edgeCheck_block_0_8
end ConvexUnfolding.SectionK.ExteriorAtlas
