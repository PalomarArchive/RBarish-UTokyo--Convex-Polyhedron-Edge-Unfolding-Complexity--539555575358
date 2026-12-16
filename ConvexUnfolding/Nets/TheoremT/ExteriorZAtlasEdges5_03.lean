module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 558 through 1100
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_558 : partCheck (edgeCheck 5) 558 192=true :=
  grouped_part 5 558 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_750 : partCheck (edgeCheck 5) 750 192=true :=
  grouped_part 5 750 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_942 : partCheck (edgeCheck 5) 942 135=true :=
  grouped_part 5 942 135 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1077 : partCheck (edgeCheck 5) 1077 3=true :=
  grouped_part 5 1077 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1080 : partCheck (edgeCheck 5) 1080 4=true :=
  grouped_part 5 1080 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1084 : partCheck (edgeCheck 5) 1084 3=true :=
  grouped_part 5 1084 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1087 : partCheck (edgeCheck 5) 1087 4=true :=
  grouped_part 5 1087 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1091 : partCheck (edgeCheck 5) 1091 10=true :=
  grouped_part 5 1091 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_3 (z : Nat) (hlo : 558≤z) (hhi : z<1101) : edgeCheck 5 z=true := by
  by_cases h0 : z<750
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_558 z (by omega) h0
  by_cases h1 : z<942
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_750 z (by omega) h1
  by_cases h2 : z<1077
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_942 z (by omega) h2
  by_cases h3 : z<1080
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1077 z (by omega) h3
  by_cases h4 : z<1084
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1080 z (by omega) h4
  by_cases h5 : z<1087
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1084 z (by omega) h5
  by_cases h6 : z<1091
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1087 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_5_1091 z (by omega) hhi

#print axioms edgeCheck_block_5_3
end ConvexUnfolding.SectionK.ExteriorAtlas
