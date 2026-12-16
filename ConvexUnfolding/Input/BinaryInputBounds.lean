module

public import ConvexUnfolding.Development.CandidateBounds
public import ConvexUnfolding.Input.BinaryParserSyntax
public import ConvexUnfolding.Input.BinaryTargetValidation

/-!
# Bit-length bounds for the actual CUN-v1 rational input

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The literal gamma syntax bounds every parsed coordinate's reduced numerator
and denominator. The bound applies to the existing total parser and mesh
constructor; no alternate unary numeric encoding is introduced.
-/

@[expose] public section

namespace ConvexUnfolding.TargetRuntime.BinaryInputBounds

open Lean.Grind Std BinaryTarget RationalArea RationalHeight SpatialInputBounds
  SpatialDevelopmentCertificate ConnectedDevelopment

/-- A binary payload grows its initial accumulator by at most one power of
two per payload bit. -/
theorem evalBits_bound (a : Nat) (bits : Word) :
    evalBits a bits < (a+1)*2^bits.length := by
  induction bits generalizing a with
  | nil => simp [evalBits]
  | cons b bs ih =>
    have hv : 2*a+bitValue b+1≤2*(a+1) := by cases b <;> simp [bitValue] <;> omega
    calc
      evalBits a (b::bs) < (2*a+bitValue b+1)*2^bs.length := ih _
      _ ≤ (2*(a+1))*2^bs.length := Nat.mul_le_mul_right _ hv
      _ = (a+1)*2^(b::bs).length := by simp [Nat.pow_succ]; grind

/-- The represented natural plus one is bounded by the length of its
literal Elias-gamma token. -/
theorem natCode_bound (n : Nat) (code : Word) (h : NatCode n code) :
    n+1≤2^code.length := by
  obtain ⟨payload,rfl,hn⟩ := h
  have hp := evalBits_bound 1 payload
  have he : (1+1)*2^payload.length=2^(payload.length+1) := by
    simp [Nat.pow_succ,Nat.mul_comm]
  rw [←hn,he] at hp
  have hh : payload.length+1≤
      (List.replicate payload.length false++true::payload).length := by simp
  exact Nat.le_trans (Nat.le_of_lt hp) (Nat.pow_le_pow_right (by decide) hh)

/-- Parsed natural syntax both consumes a bit and bounds the represented
magnitude using the length of the actual remaining source. -/
theorem natSyntax_bounds (n : Nat) (bits tail : Word) (h : NatSyntax n bits tail) :
    tail.length+1≤bits.length ∧ n+1≤2^bits.length := by
  refine ⟨parseNat_consumes bits n tail ((parseNat_iff_syntax bits n tail).mpr h),?_⟩
  obtain ⟨code,hcode,rfl⟩ := h
  exact Nat.le_trans (natCode_bound n code hcode)
    (Nat.pow_le_pow_right (by decide) (by simp))

/-- Canonical rational syntax gives a bound on the actual reduced `Rat`
coordinates, including negative values and zero. -/
theorem ratSyntax_height (q : RationalCode) (bits tail : Word)
    (h : RatSyntax q bits tail) : Height bits.length q.value := by
  obtain ⟨rest,middle,hbits,hn,hd,_⟩ := h
  have hnum := natSyntax_bounds q.numerator rest middle hn
  have hden := natSyntax_bounds q.denominatorMinusOne middle tail hd
  have hr : rest.length≤bits.length := by rw [hbits]; simp
  have hm : middle.length≤bits.length := by omega
  have hn' : q.numerator≤2^bits.length :=
    Nat.le_trans (by omega : q.numerator≤2^rest.length)
      (Nat.pow_le_pow_right (by decide) hr)
  have hd' : q.denominatorMinusOne+1≤2^bits.length :=
    Nat.le_trans hden.2 (Nat.pow_le_pow_right (by decide) hm)
  have hv : q.value = mkRat
      (if q.negative then -(Int.ofNat q.numerator) else Int.ofNat q.numerator)
      (q.denominatorMinusOne+1) := by
    rw [Rat.mkRat_eq_div]
    rfl
  have hnabs : (if q.negative then -(Int.ofNat q.numerator) else
      Int.ofNat q.numerator).natAbs=q.numerator := by
    cases q.negative <;> simp
  rw [hv]
  exact mkRat_bound _ _ _ (by omega) (by rw [hnabs]; exact hn') hd'

/-- Every coordinate of one literal vertex is bounded by its input suffix
length; the statement includes a consumed-tail bound for sequencing. -/
theorem vertexSyntax_height (v : VertexCode) (bits tail : Word)
    (h : VertexSyntax v bits tail) :
    tail.length≤bits.length ∧ Point3Height bits.length v.point := by
  have hc := parseVertex_consumes bits v tail ((parseVertex_iff_syntax bits v tail).mpr h)
  obtain ⟨s1,s2,hx,hy,hz⟩ := h
  have h1 := (parseRat_spec bits v.x s1 ((parseRat_iff_syntax bits v.x s1).mpr hx)).2
  have h2 := (parseRat_spec s1 v.y s2 ((parseRat_iff_syntax s1 v.y s2).mpr hy)).2
  refine ⟨by omega,ratSyntax_height _ _ _ hx,?_,?_⟩
  · exact height_mono (ratSyntax_height _ _ _ hy) (by omega)
  · exact height_mono (ratSyntax_height _ _ _ hz) (by omega)

/-- Every vertex in a consecutively parsed list inherits the full suffix
length bound, even if the vertex itself occurs much later in that list. -/
theorem vertexSequence_height (vs : List VertexCode) (bits tail : Word)
    (h : SequenceSyntax VertexSyntax vs bits tail) :
    tail.length≤bits.length ∧ ∀v, v∈vs → Point3Height bits.length v.point := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | @cons v vs bits middle tail hh ht ih =>
    have hv := vertexSyntax_height v bits middle hh
    refine ⟨Nat.le_trans ih.1 hv.1,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with he | he
    · subst w
      exact hv.2
    · exact point3_height_mono (ih.2 w he) hv.1

/-- Successful parsing bounds every stored spatial coordinate solely by
the literal binary word length. -/
theorem parse_vertex_height (bits : Word) (d : Data) (hp : parse bits=some d)
    (v : VertexCode) (hv : v∈d.vertices) : Point3Height bits.length v.point := by
  obtain ⟨s0,s1,s2,s3,hbits,hn,hvs,_,_⟩ := (parse_iff_syntax bits d).mp hp
  have hn' := (natSyntax_bounds d.vertices.length s0 s1 hn).1
  have hs0 : s0.length≤bits.length := by rw [hbits]; simp
  exact point3_height_mono ((vertexSequence_height _ _ _ hvs).2 v hv) (by omega)

/-- All numerical fields of a literal face record have bounded binary
magnitude. In particular its supplied area is bounded before validation. -/
def FaceNumericBounds (B : Nat) (f : FaceCode) : Prop :=
  f.a+1≤2^B ∧ f.b+1≤2^B ∧ f.c+1≤2^B ∧ Height B f.area.value

theorem faceNumericBounds_mono (A B : Nat) (f : FaceCode)
    (h : FaceNumericBounds A f) (hab : A≤B) : FaceNumericBounds B f := by
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hab
  exact ⟨Nat.le_trans h.1 hp,Nat.le_trans h.2.1 hp,Nat.le_trans h.2.2.1 hp,
    height_mono h.2.2.2 hab⟩

theorem faceSyntax_bounds (f : FaceCode) (bits tail : Word)
    (h : FaceSyntax f bits tail) :
    tail.length≤bits.length ∧ FaceNumericBounds bits.length f := by
  have hcost := parseFace_consumes bits f tail ((parseFace_iff_syntax bits f tail).mpr h)
  obtain ⟨s1,s2,s3,ha,hb,hc,hd⟩ := h
  have h1 := natSyntax_bounds f.a bits s1 ha
  have h2 := natSyntax_bounds f.b s1 s2 hb
  have h3 := natSyntax_bounds f.c s2 s3 hc
  refine ⟨by omega,h1.2,?_,?_,?_⟩
  · exact Nat.le_trans h2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.le_trans h3.2 (Nat.pow_le_pow_right (by decide) (by omega))
  · exact height_mono (ratSyntax_height _ _ _ hd) (by omega)

theorem faceSequence_bounds (fs : List FaceCode) (bits tail : Word)
    (h : SequenceSyntax FaceSyntax fs bits tail) :
    tail.length≤bits.length ∧ ∀f, f∈fs → FaceNumericBounds bits.length f := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | @cons f fs bits middle tail hh ht ih =>
    have hf := faceSyntax_bounds f bits middle hh
    refine ⟨Nat.le_trans ih.1 hf.1,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with he | he
    · subst g
      exact hf.2
    · exact faceNumericBounds_mono _ _ g (ih.2 g he) hf.1

/-- Every supplied area and index has word-length-bounded magnitude even
when a later hull or area validation step rejects the parsed data. -/
theorem parse_face_numbers (bits : Word) (d : Data) (hp : parse bits=some d)
    (f : FaceCode) (hf : f∈d.faces) : FaceNumericBounds bits.length f := by
  obtain ⟨s0,s1,s2,s3,hbits,hn,hvs,hnf,hfs⟩ := (parse_iff_syntax bits d).mp hp
  have h1 := (natSyntax_bounds d.vertices.length s0 s1 hn).1
  have h2 := (vertexSequence_height _ _ _ hvs).1
  have h3 := (natSyntax_bounds d.faces.length s2 s3 hnf).1
  have h0 : s0.length≤bits.length := by rw [hbits]; simp
  exact faceNumericBounds_mono _ _ f ((faceSequence_bounds _ _ _ hfs).2 f hf) (by omega)

/-- The fixed point default also respects every nonnegative height bound. -/
theorem point_zero_height (B : Nat) : Point3Height B (⟨0,0,0⟩ : Q3) := by
  have hz := height_mono height_zero (Nat.zero_le B)
  exact ⟨hz,hz,hz⟩

/-- Every lookup in the parsed vertex table is bounded, including the
defined zero result for an invalid index. -/
theorem pointAt_height (bits : Word) (d : Data) (hp : parse bits=some d) (i : Nat) :
    Point3Height bits.length (pointAt (points d) i) := by
  by_cases hi : i<(points d).length
  · have hm : pointAt (points d) i∈points d := by
      unfold pointAt
      exact List.mem_of_getElem (List.getElem_eq_getD (h:=hi) _)
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    rw [←he]
    exact parse_vertex_height bits d hp v hv
  · have hh : (points d).length≤i := by omega
    unfold pointAt
    rw [List.getD,List.getElem?_eq_none hh]
    exact point_zero_height _

/-- Every face manufactured from the parsed table has bounded physical
coordinates before any hull or adjacency decision. -/
theorem spatialFace_height (bits : Word) (d : Data) (hp : parse bits=some d)
    (f : FaceCode) : SpatialHeight bits.length (spatialFace (points d) f).triangle :=
  ⟨pointAt_height bits d hp f.a,pointAt_height bits d hp f.b,pointAt_height bits d hp f.c⟩

/-- A successful mesh conversion preserves exactly the mapped input-face
list; it does not replace coordinates by a geometric oracle. -/
theorem meshFromData_faces (d : Data) (m : MaskAdapter.Mesh)
    (hm : meshFromData d=some m) : m.faces=d.faces.map (spatialFace (points d)) := by
  unfold meshFromData at hm
  obtain ⟨fs,hfs,hm⟩ := Option.bind_eq_some_iff.mp hm
  try dsimp at hm
  split at hm
  next =>
    obtain ⟨es,hes,hm⟩ := Option.bind_eq_some_iff.mp hm
    try dsimp at hm
    split at hm
    next =>
      cases Option.some.inj hm
      rfl
    next => simp at hm
  next => simp at hm

/-- Every actual spatial mesh face obtained from a binary word has the
word-length coordinate exponent bound. -/
theorem parseMesh_face_height (bits : Word) (m : MaskAdapter.Mesh)
    (hp : parseMesh bits=some m) (i : Nat) (hi : i<m.faces.length) :
    SpatialHeight bits.length (MaskAdapter.faceAt m i).triangle := by
  unfold parseMesh at hp
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp hp
  have hf := meshFromData_faces d m hm
  have hmem : MaskAdapter.faceAt m i∈m.faces := by
    unfold MaskAdapter.faceAt
    exact List.mem_of_getElem (List.getElem_eq_getD (h:=hi) _)
  rw [hf] at hmem
  obtain ⟨f,_,he⟩ := List.mem_map.mp hmem
  rw [←he]
  exact spatialFace_height bits d hd f

/-- The number of actual spatial mesh faces is at most the input word
length, independently of the retained mask. -/
theorem parseMesh_face_bound (bits : Word) (m : MaskAdapter.Mesh)
    (hp : parseMesh bits=some m) : m.faces.length≤bits.length := by
  unfold parseMesh at hp
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp hp
  rw [(meshFromData_bounds d m hm).1]
  exact parse_face_bound bits d hd

end ConvexUnfolding.TargetRuntime.BinaryInputBounds
