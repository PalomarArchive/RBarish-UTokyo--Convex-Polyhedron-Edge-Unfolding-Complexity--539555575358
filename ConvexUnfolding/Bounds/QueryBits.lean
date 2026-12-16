module

public import ConvexUnfolding.Bounds.FaceBound
public import ConvexUnfolding.Bounds.QueryFields

/-! Complete wire-length bounds for the geometric query, including both headers. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open SectionI SectionI.Interface SectionJ.Assembly SectionH.Reduction.Programs
open Complexity.SAT SATEncoding CountingCNF

private theorem record_count (s : BinarySource.Source)
    (hc : Covers (List.range s.variables) s.clauses) (h3 : ∀ c ∈ s.clauses, c.length ≤ 3) :
    let d := data (BinarySource.encode s)
    d.vertices.length+d.faces.length ≤ 3000*(s.variables+s.clauses.length+1) := by
  have aux (f : CNF) (h : ∀ c ∈ f, c.length ≤ 3) : auxiliaryCount f ≤ 2*f.length := by
    induction f with
    | nil => decide
    | cons c cs ih =>
      have hw := h c (by simp)
      have ht := ih (fun d hd => h d (by simp [hd]))
      simp only [auxiliaryCount, clauseAux, List.length_cons]
      omega
  let x := BinarySource.encode s
  have hx : BinarySource.parse x = some s := BinarySource.parse_encode s hc
  have hn := srcN_of_parse hx
  change srcN x = 3*(balancedWeights s.variables s.clauses).length at hn
  rw [balancedWeights_length] at hn
  obtain ⟨o,ho⟩ := Reg.reference_some height hx
  obtain ⟨_,_,hv,_,_,_,_,hf,_⟩ := Con.physicalBody_spec height x s hx o ho
  have ha := aux s.clauses h3
  change (data x).vertices.length + (data x).faces.length ≤ _
  simp only [data, Con.bodyData, PhysicalBody.data, List.length_map]
  omega

private theorem flat_length {α : Type} (xs : List α) (f : α → List Bool) (K : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h' := Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm] using h'

/-- The serialized geometric query has linearly many records of quadratic bit length. -/
theorem query_length_factorized : ∃ C : Nat, ∀ (s : BinarySource.Source)
    (_ : Covers (List.range s.variables) s.clauses) (_ : ∀ c ∈ s.clauses, c.length ≤ 3),
    (UnfoldingQuerySize.query s).length ≤
      C*(s.variables+s.clauses.length+1)*((BinarySource.encode s).length+1)^2 := by
  obtain ⟨C, hC⟩ := query_record_envelope
  refine ⟨6038+3000*C, ?_⟩
  intro s hc h3
  let x := BinarySource.encode s
  let S := s.variables+s.clauses.length+1
  let X := (x.length+1)^2
  let V := (data x).vertices.length
  let F := (data x).faces.length
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hX : 1 ≤ X := by simp [X,Nat.pow_two,Nat.add_mul,Nat.mul_add] <;> omega
  have hx : BinarySource.parse x = some s := BinarySource.parse_encode s hc
  have hnum : V+F ≤ 3000*S := record_count s hc h3
  obtain ⟨hv,hf⟩ := hC x s hx
  have hs := Nat.add_le_add (flat_length _ _ _ hv) (flat_length _ _ _ hf)
  change _ ≤ V*(C*X)+F*(C*X) at hs
  rw [←Nat.add_mul] at hs
  have hs' := Nat.le_trans hs (Nat.mul_le_mul_right (C*X) hnum)
  have header (n : Nat) : (BinarySource.encodeNat n).length ≤ 2*n+3 := by
    rw [encodeNat_length]; have := Nat.log2_le_self (n+1); omega
  have head : 32+(BinarySource.encodeNat V).length+(BinarySource.encodeNat F).length ≤ 6038*S := by
    have := header V; have := header F; omega
  have hhead := Nat.le_trans head (show 6038*S ≤ (6038*S)*X by
    simpa using Nat.mul_le_mul_left (6038*S) hX)
  have hq : UnfoldingQuerySize.query s = bodyProgram x := queryW_valid _ x s hx
  rw [hq, body_meaning x s hx]
  simp only [Reg.encodeData, List.length_append, BinaryTarget.magic_length]
  change 32+(BinarySource.encodeNat V).length+_+(BinarySource.encodeNat F).length+_ ≤ (6038+3000*C)*S*X
  calc
    _ ≤ (6038*S)*X+(3000*S)*(C*X) := by omega
    _ = _ := by simp only [Nat.add_mul]; ac_rfl

/-- Complete CUN-v1 query bit length in the 3-CNF variable and clause counts. -/
theorem query_length_upper : ∃ C : Nat, ∀ (s : BinarySource.Source)
    (_ : Covers (List.range s.variables) s.clauses) (_ : ∀ c ∈ s.clauses, c.length ≤ 3),
    (UnfoldingQuerySize.query s).length ≤ C*(s.variables+s.clauses.length+1)^3*
      ((s.variables+s.clauses.length+2).log2+1)^2 := by
  obtain ⟨C,hC⟩ := query_length_factorized
  refine ⟨C*49^2, ?_⟩
  intro s hc h3
  let S := s.variables+s.clauses.length+1
  let K := (s.variables+s.clauses.length+2).log2+1
  have h := hC s hc h3
  have hlen := source_length_upper s hc h3
  change (BinarySource.encode s).length ≤ 48*S*K at hlen
  have hSK : 0 < S*K := Nat.mul_pos (by dsimp [S]; omega) (by dsimp [K]; omega)
  have hl : (BinarySource.encode s).length+1 ≤ 49*(S*K) := by
    rw [Nat.mul_assoc] at hlen; omega
  have hs := Nat.mul_le_mul hl hl
  rw [←Nat.pow_two,←Nat.pow_two] at hs
  calc
    _ ≤ C*S*((BinarySource.encode s).length+1)^2 := h
    _ ≤ C*S*(49*(S*K))^2 := Nat.mul_le_mul_left _ hs
    _ = (C*49^2)*S^3*K^2 := by simp only [Nat.pow_succ,Nat.pow_zero]; ac_rfl

#print axioms query_length_factorized
#print axioms query_length_upper
end ConvexUnfolding.FineGrained
