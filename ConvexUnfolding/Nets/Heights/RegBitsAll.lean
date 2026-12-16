module

public import ConvexUnfolding.Nets.Heights.SourceRegBits
public import ConvexUnfolding.Nets.Body.RegFinal

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `RegBitsStatement`: register bits of every facet of `reference H x` at `u = 4^-k`

Module `ConvexUnfolding.Nets.Heights.RegBitsAll`,
namespace `ConvexUnfolding.SectionI.SizeBounds`.

**Proved (no hypotheses):** `regBits_statement : Con.RegBitsStatement` — there are `c d` such that every
subexpression `e'` of every circuit of `Con.facetExprs g` of every facet `g` of `reference H x` has
`ratBits (value (squeezeOf k · squeezeOf k) e') ≤ c·(k + n²) + d`, `n = |x| + H x`, for every `k`.
Assembled by CON's `regBits_of_split` from CON's `regBits_fixed` (fixed part, `ConvexUnfolding.Nets.Body.RegFinal`) and
`source_reg_bits` (source part, `ConvexUnfolding.Nets.Heights.SourceRegBits`). `regBits_statement_explicit` gives the constants
(the fixed-part ones are CON's closed recursions `pB 887`, `qB 887`, never evaluated).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionB.FiniteSchedule (compressionBits reliefExponent)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice_mem)

/-- **`RegBitsStatement`** with explicit (unevaluated) constants. -/
theorem regBits_statement_explicit : ∀ x src (H : Interface.W → Nat), BinarySource.parse x=some src →
    ∀ o, Con.reference H x=some o → ∀ k : Nat, ∀ g, g∈o.facets → ∀ e, e∈Con.facetExprs g →
      Con.RegBound ((45*Con.pB 887*(2*(7541324813229314871+1)+432)+2159394272)*(k+(x.length+H x)^2)+
        ((45*(Con.pB 887*(3251660959858021359002+109706)+Con.qB 887)+54)+30950745))
        (Con.squeezeOf k*Con.squeezeOf k) e := by
  intro x src H hx o hr k g hg e he
  obtain ⟨cs,hlen,_,hcyc,_,_,hsplice⟩ :=
    Con.reference_decomposition x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  rw [hsplice,splice_mem] at hg
  rcases hg with hs|hf
  · refine Con.regBound_mono _ _ (source_reg_bits x src H hx o hr k g hs e he) ?_
    rw [Nat.add_mul]; omega
  · refine Con.regBound_mono _ _
      (Con.regBits_fixed_explicit x src H hx o hr cs hlen hcyc k g (List.mem_of_mem_drop hf) e he) ?_
    rw [Nat.add_mul]; omega

/-- **`RegBitsStatement`** (the register-level statement for REG). -/
theorem regBits_statement : Con.RegBitsStatement := by
  obtain ⟨c1,d1,h1⟩ := Con.regBits_fixed
  exact Con.regBits_of_split c1 d1 2159394272 30950745 h1 source_reg_bits

end ConvexUnfolding.SectionI.SizeBounds
