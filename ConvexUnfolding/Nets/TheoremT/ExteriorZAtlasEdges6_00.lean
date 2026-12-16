module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 0 through 48
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_0 : partCheck (edgeCheck 6) 0 3=true :=
  grouped_part 6 0 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_3 : partCheck (edgeCheck 6) 3 8=true :=
  grouped_part 6 3 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_11 : partCheck (edgeCheck 6) 11 6=true :=
  grouped_part 6 11 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_17 : partCheck (edgeCheck 6) 17 10=true :=
  grouped_part 6 17 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_27 : partCheck (edgeCheck 6) 27 4=true :=
  grouped_part 6 27 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_31 : partCheck (edgeCheck 6) 31 6=true :=
  grouped_part 6 31 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_37 : partCheck (edgeCheck 6) 37 9=true :=
  grouped_part 6 37 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_46 : partCheck (edgeCheck 6) 46 3=true :=
  grouped_part 6 46 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_0 (z : Nat) (hlo : 0≤z) (hhi : z<49) : edgeCheck 6 z=true := by
  by_cases h0 : z<3
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_0 z (by omega) h0
  by_cases h1 : z<11
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_3 z (by omega) h1
  by_cases h2 : z<17
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_11 z (by omega) h2
  by_cases h3 : z<27
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_17 z (by omega) h3
  by_cases h4 : z<31
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_27 z (by omega) h4
  by_cases h5 : z<37
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_31 z (by omega) h5
  by_cases h6 : z<46
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_37 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_6_46 z (by omega) hhi

#print axioms edgeCheck_block_6_0
end ConvexUnfolding.SectionK.ExteriorAtlas
