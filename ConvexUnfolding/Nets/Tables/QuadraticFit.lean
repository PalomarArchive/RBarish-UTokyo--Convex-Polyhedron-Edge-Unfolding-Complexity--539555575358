module

public import ConvexUnfolding.Nets.Registered.EvalFitAssembly
public import ConvexUnfolding.Nets.Body.RegFactsAll

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Quadratic annotation bounds imply registered evaluation fit

This is an additive variant of `Reg.evalFitA_of`, using CON3's proved quadratic
annotation-majorant bound. The unchanged register-coverage proposition remains
an explicit hypothesis. No constant annotation bound is assumed or redefined.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open Complexity
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionC.CircuitProgram (Node)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)
open ConvexUnfolding.RationalHeight

/-- Coverage and CON3's quadratic annotation bounds suffice for both zero-value
evaluation fit and the annotation fit used by REG2's certificate program. -/
theorem evalFitA_of_quad (constructW budE : W → W) (H : W → Nat)
    (UM cM cU dU cJ dJ : Nat)
    (hM : MacroRegFactsC UM cM) (hJ : Con.AnnFitAt cU dU cJ dJ)
    (hcov : RegCoverAll constructW H)
    (hE : ∀ a : W,
      4*(cJ+cU)*(a.length*a.length)+(4*dJ+4*cM+4*UM+4*dU+3)≤(budE a).length) :
    EvalFitA constructW budE H := by
  intro x src hx o ho nodes hc
  have hcov' := hcov x src hx o ho nodes hc
  have hcor := circuitsRep_correct hc
  generalize ha : pairWords x (List.replicate (H x) true)=a
  have hn : x.length+H x≤a.length := by rw [← ha]; exact input_len x (H x)
  have hn2 : (x.length+H x)^2≤a.length*a.length := sq_le hn
  have hE' := hE a
  generalize a.length*a.length=a2 at hE' hn2
  have key : ∀ (i : Nat) (n : Node), nodes[i]?=some n →
      Reg2.annSize n.annotation≤4*(cJ+cU)*a2+(4*dJ+4*cM+4*UM+4*dU+3) ∧
        2*Con.ratBits (SectionC.PointwiseEvaluation.value 0 n.expression)≤
          4*(cJ+cU)*a2+(4*dJ+4*cM+4*UM+4*dU+3) := by
    intro i n hi
    have hnc : n.Correct := hcor n (List.mem_of_getElem? hi)
    have eJ : cJ*(x.length+H x)^2≤cJ*a2 := Nat.mul_le_mul_left cJ hn2
    have eU : cU*(x.length+H x)^2≤cU*a2 := Nat.mul_le_mul_left cU hn2
    have e2 : 4*(cJ+cU)*a2=4*(cJ*a2)+4*(cU*a2) := by grind
    rcases hcov' i n hi with hm|⟨g,hg,e,he,hs⟩
    · obtain ⟨p,_,_,_,_,henv,_⟩ := Con.construct_spec x src hx 0 0
      obtain ⟨m,hm,hs⟩ := hm _ henv
      obtain ⟨f1,f2,f3,f4⟩ := macro_facts_of_cover hM hnc _ henv hm hs
      have f5 := f4 0 0 height_zero
      simp only [Nat.zero_add,Nat.mul_one] at f5
      have f6 := annSize_le n.annotation UM f1
      omega
    · have f := allSub_esub (hJ x src H hx o ho g hg e he) hs
      obtain ⟨⟨a',ha',hu,hv,hs'⟩,h0⟩ := f
      have ea : a'=n.annotation := by
        have h1 : annotate n.expression=some n.annotation := hnc
        exact Option.some.inj (ha'.symm.trans h1)
      subst ea
      have f6 := annSize_le n.annotation (cU*(x.length+H x)^2+dU) hu
      omega
  refine ⟨?_,?_⟩
  · intro i n hi
    have h1 := ratSize_le (SectionC.PointwiseEvaluation.value 0 n.expression)
    have := (key i n hi).2
    show _≤(budE a).length
    omega
  · intro i n hi
    exact Nat.le_trans (key i n hi).1 hE'

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.evalFitA_of_quad
