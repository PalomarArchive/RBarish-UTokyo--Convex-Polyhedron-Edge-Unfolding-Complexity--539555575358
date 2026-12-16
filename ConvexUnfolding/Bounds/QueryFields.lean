module

public import ConvexUnfolding.Bounds.QueryBudget
public import ConvexUnfolding.Bounds.SourceBits

/-! Bounds on the records written by the actual CUN-v1 encoder. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
set_option maxRecDepth 4096

open SectionI SectionI.Interface SectionJ.Assembly SectionC
open SectionB.FiniteSchedule (bitLength)
open SectionD.BinarySourceAssembly (Output)
open SectionC.PointwiseEvaluation (value)

private theorem gamma_bits (j n : Nat) (h : j ≤ n) :
    (BinarySource.encodeNat j).length ≤ 2*bitLength n+1 := by
  rw [encodeNat_length]
  have hn := Con.lt_pow_bitLength' n
  have hj : 2^(j+1).log2 ≤ 2^(bitLength n) :=
    Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)
  have hc := (Nat.le_log2 (Nat.ne_of_gt (Nat.two_pow_pos (bitLength n)))).mpr hj
  rw [Nat.log2_two_pow] at hc
  omega

private theorem encode_rat_bits (q : Rat) :
    (Reg.encodeRat (ratCode q)).length ≤ 4*Con.ratBits q+3 := by
  have hn := gamma_bits q.num.natAbs q.num.natAbs (Nat.le_refl _)
  have hd := gamma_bits (q.den-1) q.den (Nat.sub_le _ _)
  rw [Reg.encodeRat_length]
  simp only [ratCode,Con.ratBits]
  omega

private theorem physical_fields (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) :
    let k := (Con.schedule height x).k
    let B := Reg.c1F*(k+(x.length+height x)^2)+Reg.d1F
    (∀ p ∈ (Con.physicalBody height x).vertices,
      Con.ratBits p.x ≤ B+k+2 ∧ Con.ratBits p.y ≤ B+k+2 ∧ Con.ratBits p.z ≤ B+k+2) ∧
    (∀ p ∈ (Con.physicalBody height x).faces, Con.ratBits p.2 ≤ B+k+2) := by
  let k := (Con.schedule height x).k
  let sq := Con.squeezeOf k
  let B := Reg.c1F*(k+(x.length+height x)^2)+Reg.d1F
  obtain ⟨o,ho,_,_,_,_,_,_,_,_,_,_,hdom,hstore,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (height x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (height x)))
  have href : Con.reference height x = some o := ho
  have spec := Con.physicalBody_spec height x src hx o href
  have bound (f) (hf : f ∈ o.facets) (e) (he : e ∈ Con.facetExprs f) :
      Con.ratBits (value (sq*sq) e) ≤ B :=
    Con.allSub_top (P := fun e' => Con.ratBits (value (sq*sq) e') ≤ B) e
      (Reg.regBits_final x src height hx o href k f hf e he)
  constructor
  · intro p hp
    rw [spec.2.1] at hp
    change p ∈ (List.range (Con.vertexCount o)).map (Con.physicalPoint o sq) at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hv := List.mem_range.mp hi
    obtain ⟨e,he⟩ : ∃ e, Con.vertexExpr o i = some e := by
      rw [hstore i hv]
      cases hh : (Con.pointStore o _).points i with
      | some e => exact ⟨e,rfl⟩
      | none => exact absurd hv ((hdom i).mp hh)
    obtain ⟨⟨lab,f⟩,hm,hf⟩ := List.exists_of_findSome?_eq_some he
    have hf' := (List.of_mem_zip hm).2
    have he' : Con.vertexE3 o i = e := by simp [Con.vertexE3,he]
    have hcoords : e.x ∈ Con.facetExprs f ∧ e.y ∈ Con.facetExprs f ∧ e.z ∈ Con.facetExprs f := by
      rcases Con.cornerOf_corner lab f i e hf with rfl|rfl|rfl <;> simp [Con.facetExprs]
    have h1 := bound f hf' _ hcoords.1
    have h2 := bound f hf' _ hcoords.2.1
    have h3 := bound f hf' _ hcoords.2.2
    have hz := Con.ratBits_of_height _ _ (RationalHeight.height_mul (Reg.height_squeeze1 k)
      (Con.height_of_ratBits _ B h3))
    change Con.ratBits (value (sq*sq) (Con.vertexE3 o i).x) ≤ B+k+2 ∧
      Con.ratBits (value (sq*sq) (Con.vertexE3 o i).y) ≤ B+k+2 ∧
      Con.ratBits (sq*value (sq*sq) (Con.vertexE3 o i).z) ≤ B+k+2
    rw [he']; change Con.ratBits (sq*value (sq*sq) e.z) ≤ k+B+1 at hz
    omega
  · intro p hp
    have hm := spec.2.2.2.2.2.1.mem_iff.mp hp
    obtain ⟨⟨lab,f⟩,hf,rfl⟩ := List.mem_map.mp hm
    have he := bound f (List.of_mem_zip hf).2 (LiteralBodyCertificate.physicalArea f)
      (by simp [Con.facetExprs])
    have ha := Con.ratBits_of_height _ _ (RationalHeight.height_mul RationalHeight.height_two
      (Con.height_of_ratBits _ B he))
    change Con.ratBits (2 * value (sq*sq) (LiteralBodyCertificate.physicalArea f)) ≤ B+k+2
    omega

private theorem gamma_linear (n : Nat) : (BinarySource.encodeNat n).length ≤ 2*n+3 := by
  rw [encodeNat_length]; have := Nat.log2_le_self (n+1); omega

/-- Each vertex and each face occupies at most quadratically many bits in the CNS source length.
This includes the three vertex indices in every face and each reduced rational's two gamma tokens. -/
theorem query_record_envelope : ∃ C : Nat, ∀ (x : W) (src : BinarySource.Source),
    BinarySource.parse x = some src →
    (∀ v ∈ (data x).vertices, (Reg.encodeVertex v).length ≤ C*(x.length+1)^2) ∧
    (∀ f ∈ (data x).faces, (Reg.encodeFace f).length ≤ C*(x.length+1)^2) := by
  obtain ⟨D,hD⟩ := scheduled_field_budget
  refine ⟨12*D+6000, ?_⟩
  intro x src hx
  let X := (x.length+1)^2
  have hX : 1 ≤ X := by simp [X,Nat.pow_two,Nat.add_mul,Nat.mul_add] <;> omega
  have hℓ : x.length+1 ≤ X := by
    simpa [X,Nat.pow_two] using Nat.mul_le_mul_left (x.length+1) (show 1 ≤ x.length+1 by omega)
  have hB := hD x src hx
  obtain ⟨hvs,hfs⟩ := physical_fields x src hx
  have hN := Reg.srcN_le hx
  constructor
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨h1,h2,h3⟩ := hvs p hp
    have r1 := encode_rat_bits p.x
    have r2 := encode_rat_bits p.y
    have r3 := encode_rat_bits p.z
    rw [Reg.encodeVertex_length]
    simp only [pointCode]
    change _ ≤ (12*D+6000)*X
    rw [Nat.add_mul, Nat.mul_assoc]
    dsimp only at h1 h2 h3 hB
    change _ ≤ D*X at hB
    omega
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    have hlabel := (Val.faces_perm height x src hx).mem_iff.mp
      (List.mem_map.mpr ⟨p,hp,rfl⟩ : p.1 ∈ (Con.physicalBody height x).faces.map Prod.fst)
    obtain ⟨hab,hbc,hc⟩ := Val.FL_sorted _ (Val.srcN_pos x src hx) p.1 hlabel
    have ra := gamma_linear p.1.a
    have rb := gamma_linear p.1.b
    have rc := gamma_linear p.1.c
    have rd := encode_rat_bits p.2
    have hz := hfs p hp
    rw [Reg.encodeFace_length]
    change (BinarySource.encodeNat p.1.a).length + (BinarySource.encodeNat p.1.b).length +
        (BinarySource.encodeNat p.1.c).length + (Reg.encodeRat (ratCode p.2)).length ≤ (12*D+6000)*X
    rw [Nat.add_mul, Nat.mul_assoc]
    dsimp only at hz hB
    change _ ≤ D*X at hB
    omega

end ConvexUnfolding.FineGrained
