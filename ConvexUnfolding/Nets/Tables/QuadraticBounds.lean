module

public import ConvexUnfolding.Nets.Registered.EvalFitAssembly
public import ConvexUnfolding.Nets.Body.MacroRegFacts
public import ConvexUnfolding.Nets.Body.RegFactsAll

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proved macro and quadratic annotation bounds

The macro bound (`ConvexUnfolding.Nets.Body.MacroRegFacts`) is explicit. The annotation
constants are chosen from the proved quadratic bound
(`ConvexUnfolding.Nets.Body.RegFactsAll`). This unconditional choice avoids normalizing its huge
closed natural-number expressions. No unproved constant-annotation premise or
conditional choice is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI

noncomputable section

noncomputable def macroUQ : Nat := 104561105
noncomputable def macroCQ : Nat := 3251660959858021361178

theorem macro_facts_explicit : Reg.MacroRegFactsC macroUQ macroCQ := by
  unfold Reg.MacroRegFactsC macroUQ macroCQ
  exact Con.macro_reg_facts_explicit

theorem macro_facts : Reg.MacroRegFacts :=
  ⟨macroUQ,macroCQ,macro_facts_explicit⟩

theorem annotation_parameters_exist : ∃ p : Nat × Nat × Nat × Nat,
    Con.AnnFitAt p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨cU,dU,cJ,dJ,h⟩ := Con.ann_fit
  exact ⟨(cU,dU,cJ,dJ),h⟩

noncomputable def annotationParameters : Nat × Nat × Nat × Nat :=
  Classical.choose annotation_parameters_exist

theorem annotation_parameters_spec :
    Con.AnnFitAt annotationParameters.1 annotationParameters.2.1
      annotationParameters.2.2.1 annotationParameters.2.2.2 :=
  Classical.choose_spec annotation_parameters_exist

noncomputable def annCUQ : Nat := annotationParameters.1
noncomputable def annDUQ : Nat := annotationParameters.2.1
noncomputable def annCJQ : Nat := annotationParameters.2.2.1
noncomputable def annDJQ : Nat := annotationParameters.2.2.2

theorem annotation_facts : Con.AnnFitAt annCUQ annDUQ annCJQ annDJQ :=
  annotation_parameters_spec

end
end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.macro_facts
#print axioms ConvexUnfolding.SectionJ.Registered.annotation_facts
