module

public import ConvexUnfolding.Machines.MachineClock
public import ConvexUnfolding.Bounds.QuerySemantics
public import ConvexUnfolding.Bounds.SourceBits

/-! Clocked reductions from covered width-three CNF formulas to either
registered unfolding language. The solver and the source machine have the
same single-tape model. Fuel counts halting on both acceptance and rejection. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open Complexity
open SATEncoding UnfoldingQuerySize

/-- The specified machine halts on this input within this many transitions
and returns the correct Boolean answer for the language. -/
def DecidesAt (M : Machine) (L : Language) (x : Word) (t : Nat) : Prop :=
  ∃ b out, runInput M t x = some (b,out) ∧ (b = true ↔ L x)

theorem DecidesAt.mono {M : Machine} {L : Language} {x : Word} {t u : Nat}
    (h : DecidesAt M L x t) (ht : t ≤ u) : DecidesAt M L x u := by
  obtain ⟨b, out, hr, hb⟩ := h
  exact ⟨b, out, run_mono M ht (initial M x) _ hr, hb⟩

/-- Uniform transfer of an arbitrary pointwise target clock. The same source
machine works for every input and fuel, including promises restricted to the
image of the reduction and clocks that are nonmonotone in all parameters. -/
theorem decision_query_transfer (v : Variant) (solver : Machine) :
    ∃ M : Machine, ∃ c k, ∀ x fuel,
      DecidesAt solver (targetLanguage v) (geometricQuery x) fuel →
      DecidesAt M (fun x => 0 < BinarySource.count x) x (powerBound c k x.length + fuel) := by
  obtain ⟨M,c,k,h⟩ := precompose_clock geometricQuery_polyTime solver
  refine ⟨M,c,k,?_⟩
  intro x fuel hs
  obtain ⟨b,out,hr,hb⟩ := hs
  obtain ⟨time,tape,ht,hr',_⟩ := h x fuel b out hr
  exact ⟨b,tape,run_mono M ht (initial M x) _ hr',hb.trans (targetLanguage_query_iff v x)⟩

/-- Encoded input length bound for covered formulas of width at most three. -/
def formulaBitBound (n m : Nat) := 48*(n+m+1)*((n+m+2).log2+1)

/-- A time bound for decision on covered width-three CNF encodings with a
declared variable count (including variables absent from all clauses). -/
def ThreeSATWithin (F : Nat → Nat → Nat) : Prop :=
  ∃ M : Machine, ∀ s : BinarySource.Source, Covers (List.range s.variables) s.clauses →
    (∀ cl ∈ s.clauses, cl.length ≤ 3) →
    DecidesAt M (fun x => 0 < BinarySource.count x) (BinarySource.encode s)
      (F s.variables s.clauses.length)

/-- An arbitrary source time profile, allowing the polynomial cost of reading
and reducing the complete input. -/
def ThreeSATWithinPolyAdd (f : Nat → Nat → Nat) : Prop :=
  ∃ c k, ThreeSATWithin (fun n m => powerBound c k (formulaBitBound n m) + f n m)

/-- SAT hardness relative to any chosen profile f(n,m) rules out a target
solver meeting that profile on every reduced instance. The comparison uses
the real query; monotonicity and ETH are unnecessary. -/
theorem no_query_solver_of_sat_profile (v : Variant) (f : Nat → Nat → Nat)
    (hard : ¬ ThreeSATWithinPolyAdd f) :
    ¬ ∃ solver : Machine, ∀ s : BinarySource.Source, Covers (List.range s.variables) s.clauses →
      (∀ cl ∈ s.clauses, cl.length ≤ 3) →
      DecidesAt solver (targetLanguage v) (query s) (f s.variables s.clauses.length) := by
  rintro ⟨solver,h⟩
  obtain ⟨M,c,k,hM⟩ := decision_query_transfer v solver
  apply hard
  refine ⟨c,k,M,?_⟩
  intro s hc h3
  apply (hM (BinarySource.encode s) _ (h s hc h3)).mono
  exact Nat.add_le_add_right (powerBound_mono c k (source_length_upper s hc h3)) _

/-- An algorithm bounded by any monotone two-parameter clock T(F,L) in mesh
faces F and full target bits L yields a source clock in n and m. The two
polynomials respectively bound preprocessing time and query length. -/
theorem decision_face_transfer (v : Variant) (T : Nat → Nat → Nat)
    (hm : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → T a c ≤ T b d)
    (solver : Machine) (h : ∀ y mesh, BinaryTarget.parseMesh y = some mesh →
      DecidesAt solver (targetLanguage v) y (T mesh.faces.length y.length)) :
    ∃ c k d l, ThreeSATWithin (fun n m =>
      powerBound c k (formulaBitBound n m) +
        T (1828+12*n+108*m) (powerBound d l (formulaBitBound n m))) := by
  obtain ⟨M,c,k,hM⟩ := decision_query_transfer v solver
  obtain ⟨d,l,hbits⟩ := polyTime_output_length geometricQuery_polyTime
  refine ⟨c,k,d,l,M,?_⟩
  intro s hc h3
  let x := BinarySource.encode s
  obtain ⟨mesh,hmesh,hfaces⟩ := at_most_three_query_faces s hc h3
  have hb : x.length ≤ formulaBitBound s.variables s.clauses.length := source_length_upper s hc h3
  have htarget := h (query s) mesh hmesh
  apply (hM x _ htarget).mono
  exact Nat.add_le_add (powerBound_mono c k hb)
    (hm hfaces (Nat.le_trans (hbits x) (powerBound_mono d l hb)))

/-- A lower bound for the induced SAT clock excludes a solver for either
unfolding variant with the proposed face-and-bit clock. -/
theorem no_face_solver_of_sat_profile (v : Variant) (T : Nat → Nat → Nat)
    (hm : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → T a c ≤ T b d)
    (hard : ∀ c k d l, ¬ ThreeSATWithin (fun n m =>
      powerBound c k (formulaBitBound n m) +
        T (1828+12*n+108*m) (powerBound d l (formulaBitBound n m)))) :
    ¬ ∃ solver : Machine, ∀ y mesh, BinaryTarget.parseMesh y = some mesh →
      DecidesAt solver (targetLanguage v) y (T mesh.faces.length y.length) := by
  rintro ⟨solver,h⟩
  obtain ⟨c,k,d,l,ht⟩ := decision_face_transfer v T hm solver h
  exact hard c k d l ht

#print axioms decision_query_transfer
#print axioms no_query_solver_of_sat_profile
#print axioms decision_face_transfer
#print axioms no_face_solver_of_sat_profile
end ConvexUnfolding.FineGrained
