module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 0 through 202
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_0 : partCheck (edgeCheck 3) 0 87=true :=
  grouped_part 3 0 87 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_87 : partCheck (edgeCheck 3) 87 13=true :=
  grouped_part 3 87 13 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_100 : partCheck (edgeCheck 3) 100 5=true :=
  grouped_part 3 100 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_105 : partCheck (edgeCheck 3) 105 5=true :=
  grouped_part 3 105 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_110 : partCheck (edgeCheck 3) 110 39=true :=
  grouped_part 3 110 39 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_149 : partCheck (edgeCheck 3) 149 16=true :=
  grouped_part 3 149 16 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_165 : partCheck (edgeCheck 3) 165 34=true :=
  grouped_part 3 165 34 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_199 : partCheck (edgeCheck 3) 199 4=true :=
  grouped_part 3 199 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_0 (z : Nat) (hlo : 0≤z) (hhi : z<203) : edgeCheck 3 z=true := by
  by_cases h0 : z<87
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_0 z (by omega) h0
  by_cases h1 : z<100
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_87 z (by omega) h1
  by_cases h2 : z<105
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_100 z (by omega) h2
  by_cases h3 : z<110
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_105 z (by omega) h3
  by_cases h4 : z<149
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_110 z (by omega) h4
  by_cases h5 : z<165
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_149 z (by omega) h5
  by_cases h6 : z<199
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_165 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_199 z (by omega) hhi

#print axioms edgeCheck_block_3_0
end ConvexUnfolding.SectionK.ExteriorAtlas
