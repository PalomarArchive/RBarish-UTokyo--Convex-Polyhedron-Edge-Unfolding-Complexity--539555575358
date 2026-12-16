module

public import ConvexUnfolding.Input.BinaryInputBounds
public import ConvexUnfolding.Nets.PropW.BodyView

/-! A logarithmic saving in the edge budget of the actual binary mesh parser. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open BinaryTarget
open TargetRuntime.BinaryInputBounds

private def short (k : Nat) (e : EdgeLabel) : Bool :=
  decide (e.1 < 2^k ∧ e.2 < 2^k)

private def charge (k n : Nat) : Nat := if n < 2^k then 0 else k+1

private theorem token_charge (k n : Nat) {bits tail : Word} (h : NatSyntax n bits tail) :
    charge k n + tail.length ≤ bits.length := by
  obtain ⟨code, hc, rfl⟩ := h
  have bound := natCode_bound n code hc
  simp only [List.length_append, Nat.add_le_add_iff_right]
  unfold charge
  split
  · exact Nat.zero_le _
  · have small : k < code.length := by
      by_cases hle : code.length ≤ k
      · have hpow := Nat.pow_le_pow_right (by decide : 0<2) hle
        omega
      · omega
    omega

private theorem triple_charge (k : Nat) (f : FaceCode) :
    (k+1)*([(f.a,f.b),(f.a,f.c),(f.b,f.c)] : List EdgeLabel).countP
      (fun e => ¬ short k e) ≤ 2*(charge k f.a + charge k f.b + charge k f.c) := by
  by_cases a : f.a < 2^k <;> by_cases b : f.b < 2^k <;> by_cases c : f.c < 2^k <;>
    simp [short, charge, a, b, c, List.countP_cons, Nat.mul_add] <;>
    repeat first | split
  all_goals omega

private theorem face_charge (k : Nat) {f : FaceCode} {bits tail : Word}
    (h : FaceSyntax f bits tail) :
    charge k f.a + charge k f.b + charge k f.c + tail.length ≤ bits.length := by
  obtain ⟨a,b,c,ha,hb,hc,hr⟩ := h
  have a' := token_charge k _ ha
  have b' := token_charge k _ hb
  have c' := token_charge k _ hc
  obtain ⟨_,_,rfl,hn,hd,_⟩ := hr
  have hn' := (natSyntax_bounds _ _ _ hn).1
  have hd' := (natSyntax_bounds _ _ _ hd).1
  simp only [List.length_cons] at *
  omega

private theorem occurrence_charge (k : Nat) {fs : List FaceCode} {bits tail : Word}
    (h : SequenceSyntax FaceSyntax fs bits tail) :
    (k+1) * (edgeOccurrences (fs.map FaceCode.label)).countP (fun e => ¬ short k e)
      + 2*tail.length ≤ 2*bits.length := by
  induction h with
  | nil => simp [edgeOccurrences]
  | @cons f fs bits middle tail head rest ih =>
    have hf := face_charge k head
    have ht := triple_charge k f
    change (k+1) * (([(f.a,f.b),(f.a,f.c),(f.b,f.c)] : List EdgeLabel) ++
      edgeOccurrences (fs.map FaceCode.label)).countP (fun e => ¬ short k e) + _ ≤ _
    rw [List.countP_append, Nat.mul_add]
    omega

private theorem parsed_occurrence_charge (k : Nat) {bits : Word} {d : Data}
    (hp : parse bits = some d) :
    (k+1) * (edgeOccurrences (faceLabels d)).countP (fun e => ¬ short k e) ≤ 2*bits.length := by
  obtain ⟨s0,s1,s2,s3,he,hv,hvs,hf,hfs⟩ := (parse_iff_syntax bits d).mp hp
  have hv' := (natSyntax_bounds _ _ _ hv).1
  have hf' := (natSyntax_bounds _ _ _ hf).1
  have hvs' := vertex_sequence_consumes _ _ _ hvs
  have hfs' := occurrence_charge k hfs
  change (k+1) * (edgeOccurrences (d.faces.map FaceCode.label)).countP _ ≤ _
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hfs'
  rw [he, List.length_append]
  omega

private theorem short_count (k : Nat) (es : List EdgeLabel) (hn : es.Nodup) :
    es.countP (short k) ≤ 2^k * 2^k := by
  let r := List.range (2^k)
  let pairs := r.flatMap (fun a => r.map (fun b => (a,b)))
  have lengthPairs : pairs.length = (2^k)*(2^k) := by
    have constSum (l : List Nat) : (l.map (fun _ => 2^k)).sum = l.length * 2^k := by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]
    simp [pairs, r, List.length_flatMap,constSum]
  rw [List.countP_eq_length_filter, ← lengthPairs]
  apply List.Nodup.length_le_of_subset (hn.filter _)
  intro e he
  obtain ⟨_,h⟩ := List.mem_filter.mp he
  have ⟨ha,hb⟩ := of_decide_eq_true h
  exact List.mem_flatMap.mpr ⟨e.1,List.mem_range.mpr ha,
    List.mem_map.mpr ⟨e.2,List.mem_range.mpr hb,rfl⟩⟩

private theorem distinct_charge (k : Nat) (fs : List FacetLabel) :
    (edgeLabels fs).countP (fun e => ¬ short k e) ≤
      (edgeOccurrences fs).countP (fun e => ¬ short k e) := by
  have hn := HullEdgeIncidence.edgeLabels_nodup fs
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (hn.filter _)
  intro e he
  obtain ⟨he, hp⟩ := List.mem_filter.mp he
  apply List.mem_filter.mpr
  have perm := List.mergeSort_perm (unique (edgeOccurrences fs)) edgeLE
  exact ⟨(mem_unique _ _).mp (perm.mem_iff.mp he),hp⟩

/-- The number of distinct mesh edges times the logarithm of the whole input length
is at most twelve times the input length. -/
theorem parsed_edge_log_bound {bits : Word} {M : MaskAdapter.Mesh}
    (h : parseMesh bits = some M) :
    M.edges.length * (bits.length.log2 + 1) ≤ 12 * bits.length := by
  unfold parseMesh at h
  obtain ⟨d,hp,hm⟩ := Option.bind_eq_some_iff.mp h
  rw [SectionI.PropW.BodyView.edges_length d M hm]
  let L := bits.length
  let k := L.log2 / 4
  let es := edgeLabels (faceLabels d)
  change es.length * (L.log2+1) ≤ 12*L
  have lengthPos : L ≠ 0 := by
    obtain ⟨s0,_,_,_,he,_⟩ := (parse_iff_syntax bits d).mp hp
    simp [L,he,magic_length]
  have ratio : L.log2+1 ≤ 4*(k+1) := by dsimp [k]; omega
  have hs := short_count k es (HullEdgeIncidence.edgeLabels_nodup _)
  have hc := distinct_charge k (faceLabels d)
  have hh := Nat.le_trans (Nat.mul_le_mul_left (k+1) hc) (parsed_occurrence_charge k hp)
  have cube : (2^k * 2^k) * (k+1) ≤ L := by
    have ht : k+1 ≤ 2^k := Nat.lt_two_pow_self
    calc
      _ ≤ (2^k * 2^k) * 2^k := Nat.mul_le_mul_left _ ht
      _ = 2^(k+k+k) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2^L.log2 := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
      _ ≤ L := Nat.log2_self_le lengthPos
  have hsmall := Nat.le_trans (Nat.mul_le_mul_right (k+1) hs) cube
  have hbig : es.countP (fun e => ¬short k e) * (k+1) ≤ 2*L := by
    simpa only [es,L,Nat.mul_comm] using hh
  have total : es.length*(k+1) ≤ 3*L := by
    rw [List.length_eq_countP_add_countP (short k), Nat.add_mul]
    omega
  calc
    _ ≤ es.length*(4*(k+1)) := Nat.mul_le_mul_left _ ratio
    _ = 4*(es.length*(k+1)) := by ac_rfl
    _ ≤ 4*(3*L) := Nat.mul_le_mul_left 4 total
    _ = _ := by omega

theorem parsed_edge_budget {bits : Word} {M : MaskAdapter.Mesh}
    (h : parseMesh bits = some M) :
    M.edges.length ≤ 12*bits.length / (bits.length.log2 + 1) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (parsed_edge_log_bound h)

/-- For every constant, the edge budget eventually uses at most its reciprocal
fraction of the encoded length. -/
theorem edge_budget_sublinear (c : Nat) : ∃ L0, ∀ L ≥ L0,
    c * (12*L / (L.log2+1)) ≤ L := by
  refine ⟨2^(12*c),fun L hL => ?_⟩
  have hp : L ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hL)
  have hl := (Nat.le_log2 hp).mpr hL
  have hm := Nat.mul_le_mul_right (12*L / (L.log2+1))
    (show 12*c ≤ L.log2+1 by omega)
  have hq := Nat.div_mul_le_self (12*L) (L.log2+1)
  rw [Nat.mul_comm (L.log2+1) _] at hm
  rw [Nat.mul_assoc] at hm
  omega

#print axioms parsed_edge_budget
end ConvexUnfolding.FineGrained
