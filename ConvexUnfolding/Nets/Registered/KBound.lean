module

public import ConvexUnfolding.Nets.Registered.CoreAssembly2

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The squeeze-power clamp bound `KBound`

Module `ConvexUnfolding.Nets.Registered.KBound`.

`KBound cB dB H` (from `ConvexUnfolding.Nets.Registered.CoreAssembly`) says the unary clamp of the squeeze power in
the core program never cuts the true value on valid words. Here it is derived, with explicit
constants, from three linear bounds:

* `SqueezeBound c d`: `squeezePower ≤ c*(N + bitLength T + H + A + A0 + Cv + Cp) + d`;
* `SizeFit cS dS H`: `A + A0 + Cv ≤ cS*(|x| + H x) + dS` on valid words. This is
  `Con.SizeBoundsStatement` with its constants fixed (`sizeFit_of_statement`);
* `TBitBound cT dT`: `bitLength (srcT x) ≤ cT*|x| + dT` on valid words.

Together with `srcN x ≤ 12|x|` (`srcN_le`) and `Cp ≤ Cv` (`Con.Cp_le_Cv`).

Proved:
* `kBound_of : SqueezeBound c d → SizeFit cS dS H → TBitBound cT dT →
   KBound (c*(13+cT+2*cS)) (c*(dT+2*dS)+d) H`;
* `kBound_exists : SqueezeBound c d → Con.SizeBoundsStatement → TBitBound cT dT → ∃ cB dB, KBound cB dB H`.

The three bounds are hypotheses here. `SqueezeBound 8000 200000` is proved in
`ConvexUnfolding.Nets.Registered.Squeeze` and `TBitBound 24 0` in
`ConvexUnfolding.Nets.Registered.BodyFinal`. The final program uses the quadratic size bound
instead of `Con.SizeBoundsStatement` (`kBoundQ_of` in
`ConvexUnfolding.Nets.Registered.CoreAssembly3`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionI.Interface

/-- Linear bound on the bit length of the padded target. -/
def TBitBound (cT dT : Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src →
    SectionB.FiniteSchedule.bitLength (srcT x)≤cT*x.length+dT

/-- `Con.SizeBoundsStatement` with fixed constants, at a fixed height function. -/
def SizeFit (cS dS : Nat) (H : W → Nat) : Prop :=
  ∀x src o, BinarySource.parse x=some src → Con.reference H x=some o →
    o.certificate.error+o.certificate.domain+Con.Cv o≤cS*(x.length+H x)+dS

theorem sizeFit_of_statement (h : Con.SizeBoundsStatement) : ∃cS dS, ∀H, SizeFit cS dS H := by
  obtain ⟨c,d,hcd⟩ := h
  exact ⟨c,d,fun H x src o hx ho => hcd x src o H hx ho⟩

theorem kBound_of (c d cS dS cT dT : Nat) (H : W → Nat) (hq : SqueezeBound c d)
    (hs : SizeFit cS dS H) (ht : TBitBound cT dT) :
    KBound (c*(13+cT+2*cS)) (c*(dT+2*dS)+d) H := by
  intro x src hx o ho
  have h1 := hq (srcN x) (srcT x) (H x) o.certificate.error o.certificate.domain (Con.Cv o) (Con.Cp o)
  have hN := srcN_le hx
  have hT := ht x src hx
  have hS := hs x src o hx ho
  have hCp := Con.Cp_le_Cv o
  generalize hal : (Complexity.pairWords x (List.replicate (H x) true)).length=a
  have ha : a=2*x.length+1+H x := by
    rw [← hal, Complexity.pairWords_length, List.length_replicate]
  have e1 : cT*x.length≤cT*a := Nat.mul_le_mul_left _ (by omega)
  have e2 : cS*(x.length+H x)≤cS*a := Nat.mul_le_mul_left _ (by omega)
  have hin : srcN x+SectionB.FiniteSchedule.bitLength (srcT x)+H x+o.certificate.error+
      o.certificate.domain+Con.Cv o+Con.Cp o≤13*a+cT*a+2*(cS*a)+(dT+2*dS) := by omega
  have h2 := Nat.mul_le_mul_left c hin
  have e3 : c*(13*a+cT*a+2*(cS*a)+(dT+2*dS))=c*(13+cT+2*cS)*a+c*(dT+2*dS) := by
    rw [Nat.mul_assoc c,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
    simp only [Nat.mul_add]
  omega

theorem kBound_exists (c d cT dT : Nat) (H : W → Nat) (hq : SqueezeBound c d)
    (hs : Con.SizeBoundsStatement) (ht : TBitBound cT dT) : ∃cB dB, KBound cB dB H := by
  obtain ⟨cS,dS,hf⟩ := sizeFit_of_statement hs
  exact ⟨_,_,kBound_of c d cS dS cT dT H hq (hf H) ht⟩

end ConvexUnfolding.SectionI.Reg
