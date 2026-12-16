module

public import ConvexUnfolding.Nets.Assembly.Common
public import ConvexUnfolding.Formula.CNSEncoding
public import ConvexUnfolding.Nets.Labels.ReferencePoints

/-! Combinatorial sizes of the serialized unfolding query on 3-CNF formulas. -/
@[expose] public section
namespace ConvexUnfolding.UnfoldingQuerySize

open Complexity.SAT SATEncoding CountingCNF SectionI SectionI.Interface
open SectionJ.Assembly SectionH.Reduction.Programs

/-- The target decision and counting reductions use this same geometric query. -/
noncomputable def query (s : BinarySource.Source) := queryW bodyProgram (BinarySource.encode s)

/-- The two target parsers recover the vertex records and the checked mesh from the query. -/
theorem query_sizes (s : BinarySource.Source) (hc : Covers (List.range s.variables) s.clauses) :
    let a := auxiliaryCount s.clauses
    let n := s.variables
    let m := s.clauses.length
    ∃ (d : BinaryTarget.Data) (M : MaskAdapter.Mesh),
      BinaryTarget.parse (query s) = some d ∧ BinaryTarget.parseMesh (query s) = some M ∧
      d.vertices.length = 916 + 6*n + 6*m + 24*a ∧
      M.faces.length = 1828 + 12*n + 12*m + 48*a ∧
      M.edges.length = 2742 + 18*n + 18*m + 72*a := by
  dsimp only
  let x := BinarySource.encode s
  have hx : BinarySource.parse x = some s := BinarySource.parse_encode s hc
  have hq : query s = bodyProgram x := queryW_valid bodyProgram x s hx
  have hn := srcN_of_parse hx
  change srcN x = 3 * (balancedWeights s.variables s.clauses).length at hn
  rw [balancedWeights_length] at hn
  obtain ⟨o, ho⟩ := Reg.reference_some height hx
  obtain ⟨_, _, hV, _, _, _, _, hF, _, _⟩ := Con.physicalBody_spec height x s hx o ho
  obtain ⟨hcan, hsome, hE⟩ := body_valid x s hx
  have hparse : BinaryTarget.parse (bodyProgram x) = some (data x) := by
    rw [body_meaning x s hx]
    exact Reg.encodeData_spec _ hcan
  have hmesh : BinaryTarget.meshFromData (data x) = some (mesh x) := by
    cases h : BinaryTarget.meshFromData (data x) with
    | none => simp [h] at hsome
    | some M => simp [mesh, meshOf, h]
  have hm := (BinaryTarget.meshFromData_bounds _ _ hmesh).1
  have hv : (data x).vertices.length = (Con.physicalBody height x).vertices.length := by
    simp only [data, Con.bodyData, PhysicalBody.data, List.length_map]
  have hf : (data x).faces.length = (Con.physicalBody height x).faces.length := by
    simp only [data, Con.bodyData, PhysicalBody.data, List.length_map]
  change (mesh x).edges.length = 2697 + 3 * srcN x at hE
  refine ⟨data x, mesh x, hq ▸ hparse, hq ▸ body_parse x s hx, ?_, ?_, ?_⟩ <;> omega

private theorem aux_exact_three (f : CNF) (h : ∀ c ∈ f, c.length = 3) :
    auxiliaryCount f = 2 * f.length := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have hcs := ih (fun d hd => h d (by simp [hd]))
    simp only [auxiliaryCount, clauseAux, List.length_cons, hc, hcs]
    omega

/-- Exact counts for clauses with three literal occurrences, including repeated literals. -/
theorem exact_three_query_sizes (s : BinarySource.Source)
    (hc : Covers (List.range s.variables) s.clauses) (h3 : ∀ c ∈ s.clauses, c.length = 3) :
    ∃ (d : BinaryTarget.Data) (M : MaskAdapter.Mesh),
      BinaryTarget.parse (query s) = some d ∧ BinaryTarget.parseMesh (query s) = some M ∧
      d.vertices.length = 916 + 6*s.variables + 54*s.clauses.length ∧
      M.faces.length = 1828 + 12*s.variables + 108*s.clauses.length ∧
      M.edges.length = 2742 + 18*s.variables + 162*s.clauses.length := by
  obtain ⟨d, M, hd, hm, hv, hf, he⟩ := query_sizes s hc
  have h := aux_exact_three s.clauses h3
  refine ⟨d, M, hd, hm, ?_, ?_, ?_⟩ <;> omega

/-- Upper bound on the number of faces for clauses of width at most three. -/
theorem at_most_three_query_faces (s : BinarySource.Source)
    (hc : Covers (List.range s.variables) s.clauses) (h3 : ∀ c ∈ s.clauses, c.length ≤ 3) :
    ∃ M, BinaryTarget.parseMesh (query s) = some M ∧
      M.faces.length ≤ 1828 + 12*s.variables + 108*s.clauses.length := by
  have aux (f : CNF) (h : ∀ c ∈ f, c.length ≤ 3) : auxiliaryCount f ≤ 2 * f.length := by
    induction f with
    | nil => decide
    | cons c cs ih =>
      have hc' := h c (by simp)
      have hcs := ih (fun d hd => h d (by simp [hd]))
      simp only [auxiliaryCount, clauseAux, List.length_cons]
      omega
  obtain ⟨_, M, _, hm, _, hf, _⟩ := query_sizes s hc
  have h := aux s.clauses h3
  exact ⟨M, hm, by omega⟩

#print axioms exact_three_query_sizes
#print axioms at_most_three_query_faces
end ConvexUnfolding.UnfoldingQuerySize
