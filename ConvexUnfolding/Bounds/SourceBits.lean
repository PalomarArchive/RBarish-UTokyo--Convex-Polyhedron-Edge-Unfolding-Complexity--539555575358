module

public import ConvexUnfolding.Formula.CNSEncoding

/-! Bit lengths of the CNS source encoding on bounded-width formulas. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open BinarySource SATEncoding

/-- The payload of an Elias gamma code has one digit per binary position below the leading one. -/
theorem binaryTail_length (n : Nat) : (binaryTail n).length = n.log2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 1
    · rw [binaryTail, ite_eq_left h, Nat.log2_def, ite_eq_right (by omega)]
      rfl
    · have lt : n/2 < n := Nat.div_lt_self (by omega) (by decide)
      rw [binaryTail, ite_eq_right h, List.length_append, ih _ lt, Nat.log2_def n,
        ite_eq_left (by omega)]
      rfl

/-- Exact bit cost of the length and index tokens used by both wire formats. -/
theorem encodeNat_length (n : Nat) : (encodeNat n).length = 2*(n+1).log2 + 1 := by
  dsimp only [encodeNat]
  simp only [List.length_append, List.length_replicate, List.length_cons, binaryTail_length]
  omega

private theorem gammaLog_mono {a b : Nat} (ha : 0<a) (hab : a≤b) : a.log2≤b.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) hab)

private theorem concat_length_bound {α β : Type} (xs : List α) (f : α → List β) (K : Nat)
    (h : ∀ x ∈ xs, (f x).length≤K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm] using Nat.add_le_add hx ht

/-- The unary variable count and the clause headers each consume actual bits. -/
theorem source_length_lower (s : BinarySource.Source) (hc : Covers (List.range s.variables) s.clauses) :
    s.variables + s.clauses.length ≤ (BinarySource.encode s).length := by
  have := BinarySource.parse_size_bound _ s (BinarySource.parse_encode s hc)
  omega

/-- Explicit O((n+m+1) log(n+m+2)) upper bound, including the 32-bit header. -/
theorem source_length_upper (s : BinarySource.Source) (hc : Covers (List.range s.variables) s.clauses)
    (h3 : ∀ c ∈ s.clauses, c.length ≤ 3) :
    (BinarySource.encode s).length ≤
      48 * (s.variables+s.clauses.length+1) * ((s.variables+s.clauses.length+2).log2+1) := by
  let n := s.variables
  let m := s.clauses.length
  let K := (n+m+2).log2+1
  have hK : 1≤K := by simp [K]
  have hm : (encodeNat m).length≤2*K := by
    rw [encodeNat_length]
    have := gammaLog_mono (a:=m+1) (b:=n+m+2) (by omega) (by omega)
    dsimp only [K]; omega
  have clauses : (s.clauses.flatMap encodeClause).length≤m*(11*K) := by
    apply concat_length_bound
    intro c hc'
    have hw := h3 c hc'
    have hlen : (encodeNat c.length).length ≤ 5 := by
      rw [encodeNat_length]
      have q := gammaLog_mono (a:=c.length+1) (b:=4) (by omega) (by omega)
      change (c.length+1).log2 ≤ 2 at q
      omega
    have hls : (c.flatMap encodeLiteral).length ≤ c.length * (2*K) := by
      apply concat_length_bound
      intro l hl
      have hv : l.var<n := List.mem_range.mp (hc c hc' l hl)
      have q := gammaLog_mono (a:=l.var+1) (b:=n+m+2) (by omega) (by omega)
      change (encodeNat l.var).length + 1 ≤ 2*K
      rw [encodeNat_length]
      dsimp only [K]; omega
    have hf := Nat.le_trans hls (Nat.mul_le_mul_right (2*K) hw)
    change (encodeNat c.length ++ c.flatMap encodeLiteral).length ≤ 11*K
    rw [List.length_append]; omega
  change (BinarySource.magic ++ List.replicate n true ++
    false :: (encodeNat m ++ s.clauses.flatMap encodeClause)).length ≤ 48 * (n+m+1)*K
  simp only [List.length_append, BinarySource.magic_length, List.length_replicate, List.length_cons]
  have hn : n≤n*K := by simpa using Nat.mul_le_mul_left n hK
  calc
    32+n+((encodeNat m).length+(s.clauses.flatMap encodeClause).length+1)
        ≤ (n+11*m+35)*K := by
          simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm m 11] at *
          omega
    _ ≤ 48*(n+m+1)*K := Nat.mul_le_mul_right K (by omega)

#print axioms source_length_upper
#print axioms source_length_lower
end ConvexUnfolding.FineGrained
