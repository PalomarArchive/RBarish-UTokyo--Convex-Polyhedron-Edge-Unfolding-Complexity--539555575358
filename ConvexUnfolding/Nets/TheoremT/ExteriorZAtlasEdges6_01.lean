module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 49 through 120
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_49 : partCheck (edgeCheck 6) 49 2=true :=
  grouped_part 6 49 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_51 : partCheck (edgeCheck 6) 51 2=true :=
  grouped_part 6 51 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_53 : partCheck (edgeCheck 6) 53 2=true :=
  grouped_part 6 53 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_55 : partCheck (edgeCheck 6) 55 3=true :=
  grouped_part 6 55 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_58 : partCheck (edgeCheck 6) 58 2=true :=
  grouped_part 6 58 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_60 : partCheck (edgeCheck 6) 60 4=true :=
  grouped_part 6 60 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_64 : partCheck (edgeCheck 6) 64 51=true :=
  grouped_part 6 64 51 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_115 : partCheck (edgeCheck 6) 115 6=true :=
  grouped_part 6 115 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_1 (z : Nat) (hlo : 49≤z) (hhi : z<121) : edgeCheck 6 z=true := by
  by_cases h0 : z<51
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_49 z (by omega) h0
  by_cases h1 : z<53
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_51 z (by omega) h1
  by_cases h2 : z<55
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_53 z (by omega) h2
  by_cases h3 : z<58
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_55 z (by omega) h3
  by_cases h4 : z<60
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_58 z (by omega) h4
  by_cases h5 : z<64
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_60 z (by omega) h5
  by_cases h6 : z<115
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_64 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_6_115 z (by omega) hhi

#print axioms edgeCheck_block_6_1
end ConvexUnfolding.SectionK.ExteriorAtlas
