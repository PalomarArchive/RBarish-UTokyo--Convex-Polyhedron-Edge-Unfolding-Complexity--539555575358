module

public import ConvexUnfolding.Nets.Registered.CoverBase
public import ConvexUnfolding.Nets.Registered.SSA

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Every register emitted by a compiled template is a subterm of the template's value

Module `ConvexUnfolding.Nets.Registered.CoverCompile`.

Generic facts about `VExpr.compile` / `compileList` (`ConvexUnfolding.Nets.Registered.SSA`), needing **no** `annotate`
side condition (a successful `run` is assumed instead):
* `run_split`, `run_single`: decomposition of a successful run of a concatenation / one instruction;
* **`compile_sub`**: if every slot register holds its expression and running the compiled code of `t`
  succeeds with `out`, then `out = nodes ++ new`, the result register holds `t.subst σ`, and every node
  of `new` has an expression that is a subterm (`ESub`) of `t.subst σ`;
* **`compileList_sub`**: the same for a list of templates (each new node is a subterm of some
  `t.subst σ`, `t ∈ ts`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node instruction)

theorem run_split {env out : List Node} {p q : List Instruction}
    (h : SectionC.CircuitProgram.run env (p++q)=some out) :
    ∃ mid, SectionC.CircuitProgram.run env p=some mid ∧ SectionC.CircuitProgram.run mid q=some out := by
  rw [run_append] at h
  exact Option.bind_eq_some_iff.mp h

theorem run_single {env out : List Node} {i : Instruction}
    (h : SectionC.CircuitProgram.run env [i]=some out) : ∃ n, instruction env i=some n ∧ out=env++[n] := by
  unfold SectionC.CircuitProgram.run at h
  obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨n,hn,(Option.some.inj h).symm⟩

theorem idxN_get {nodes : List Node} {i : Nat} {e : Expr} (h : IdxN nodes i e) {n : Node}
    (hn : nodes[i]?=some n) : n.expression=e := by
  obtain ⟨n',hn',he⟩ := h
  rw [hn] at hn'
  cases hn'
  exact he

theorem instr_neg {env : List Node} {r : Nat} {e : Expr} (hr : IdxN env r e) {n : Node}
    (h : instruction env (.negate r)=some n) : n.expression=.neg e := by
  obtain ⟨a,ha,hae⟩ := hr
  simp only [instruction,ha,Option.bind_eq_bind,Option.bind_some] at h
  cases Option.some.inj h
  rw [hae]

theorem instr_inv {env : List Node} {r : Nat} {e : Expr} (hr : IdxN env r e) {n : Node}
    (h : instruction env (.inverse r)=some n) : n.expression=.inv e := by
  obtain ⟨a,ha,hae⟩ := hr
  simp only [instruction,ha,Option.bind_eq_bind,Option.bind_some] at h
  split at h
  · cases h
  · cases Option.some.inj h
    rw [hae]

theorem instr_add {env : List Node} {r s : Nat} {e f : Expr} (hr : IdxN env r e) (hs : IdxN env s f) {n : Node}
    (h : instruction env (.add r s)=some n) : n.expression=.add e f := by
  obtain ⟨a,ha,hae⟩ := hr
  obtain ⟨b,hb,hbe⟩ := hs
  simp only [instruction,ha,hb,Option.bind_eq_bind,Option.bind_some] at h
  cases Option.some.inj h
  rw [hae,hbe]

theorem instr_mul {env : List Node} {r s : Nat} {e f : Expr} (hr : IdxN env r e) (hs : IdxN env s f) {n : Node}
    (h : instruction env (.multiply r s)=some n) : n.expression=.mul e f := by
  obtain ⟨a,ha,hae⟩ := hr
  obtain ⟨b,hb,hbe⟩ := hs
  simp only [instruction,ha,hb,Option.bind_eq_bind,Option.bind_some] at h
  cases Option.some.inj h
  rw [hae,hbe]

theorem idxN_last (env : List Node) (n : Node) : IdxN (env++[n]) env.length n.expression :=
  ⟨n,idx_last env n,rfl⟩

theorem mem_snoc_cases {α : Type} {l : List α} {a b : α} (h : b∈l++[a]) : b∈l ∨ b=a := by
  rcases List.mem_append.mp h with h|h
  · exact Or.inl h
  · exact Or.inr (List.mem_singleton.mp h)

/-- **Every register emitted by a compiled template is a subterm of its value.** -/
theorem compile_sub (slots : Nat → Nat) (σ : Nat → Expr) : ∀ (t : VExpr) (nodes out : List Node),
    t.AllVars (fun i => IdxN nodes (slots i) (σ i)) →
    SectionC.CircuitProgram.run nodes (t.compile slots nodes.length).1=some out →
    ∃ new, out=nodes++new ∧ IdxN out (t.compile slots nodes.length).2 (t.subst σ) ∧
      ∀ m, m∈new → ESub m.expression (t.subst σ) := by
  intro t
  induction t with
  | var i =>
    intro nodes out hv hr
    simp only [VExpr.compile,SectionC.CircuitProgram.run,Option.some.injEq] at hr
    subst hr
    exact ⟨[],by simp,hv,by simp⟩
  | const q =>
    intro nodes out _ hr
    obtain ⟨n,hn,rfl⟩ := run_single hr
    simp only [instruction,Option.some.injEq] at hn
    subst hn
    exact ⟨[_],rfl,idxN_last _ _,by intro m hm; simp at hm; subst hm; exact esub_refl _⟩
  | param =>
    intro nodes out _ hr
    obtain ⟨n,hn,rfl⟩ := run_single hr
    simp only [instruction,Option.some.injEq] at hn
    subst hn
    exact ⟨[_],rfl,idxN_last _ _,by intro m hm; simp at hm; subst hm; exact esub_refl _⟩
  | neg a iha =>
    intro nodes out hv hr
    obtain ⟨mid,h1,h2⟩ := run_split hr
    obtain ⟨new1,rfl,ia,hs1⟩ := iha nodes _ hv h1
    obtain ⟨n,hn,rfl⟩ := run_single h2
    have hl := run_length _ _ _ h1
    refine ⟨new1++[n],by simp,?_,?_⟩
    · have e : nodes.length+(a.compile slots nodes.length).1.length=(nodes++new1).length := by
        simp at hl ⊢; omega
      show IdxN _ (nodes.length+(a.compile slots nodes.length).1.length) _
      rw [e]; show IdxN _ _ (Expr.neg (a.subst σ)); rw [← instr_neg ia hn]; exact idxN_last _ _
    · intro m hm
      rcases mem_snoc_cases hm with hm|hm
      · exact esub_neg (hs1 m hm)
      · subst hm; rw [instr_neg ia hn]; exact esub_refl _
  | inv a iha =>
    intro nodes out hv hr
    obtain ⟨mid,h1,h2⟩ := run_split hr
    obtain ⟨new1,rfl,ia,hs1⟩ := iha nodes _ hv h1
    obtain ⟨n,hn,rfl⟩ := run_single h2
    have hl := run_length _ _ _ h1
    refine ⟨new1++[n],by simp,?_,?_⟩
    · have e : nodes.length+(a.compile slots nodes.length).1.length=(nodes++new1).length := by
        simp at hl ⊢; omega
      show IdxN _ (nodes.length+(a.compile slots nodes.length).1.length) _
      rw [e]; show IdxN _ _ (Expr.inv (a.subst σ)); rw [← instr_inv ia hn]; exact idxN_last _ _
    · intro m hm
      rcases mem_snoc_cases hm with hm|hm
      · exact esub_inv (hs1 m hm)
      · subst hm; rw [instr_inv ia hn]; exact esub_refl _
  | add a b iha ihb =>
    intro nodes out hv hr
    simp only [VExpr.compile] at hr ⊢
    obtain ⟨mid2,h12,h3⟩ := run_split hr
    obtain ⟨mid1,h1,h2⟩ := run_split h12
    obtain ⟨new1,rfl,ia,hs1⟩ := iha nodes _ hv.1 h1
    have hl1 := run_length _ _ _ h1
    have eb : nodes.length+(a.compile slots nodes.length).1.length=(nodes++new1).length := by
      simp at hl1 ⊢; omega
    generalize hB : b.compile slots (nodes.length+(a.compile slots nodes.length).1.length)=Bc at h2 h3 ⊢
    rw [eb] at hB
    rw [← hB] at h2
    obtain ⟨new2,rfl,ib,hs2⟩ := ihb (nodes++new1) _
      (VExpr.AllVars.mono (fun i h => idx_extend h new1) _ hv.2) h2
    rw [hB] at ib h2
    obtain ⟨n,hn,rfl⟩ := run_single h3
    have hl2 := run_length _ _ _ h2
    have ia' := idx_extend ia new2
    have hexp : n.expression=Expr.add (a.subst σ) (b.subst σ) := instr_add ia' ib hn
    refine ⟨new1++new2++[n],by simp,?_,?_⟩
    · have e : nodes.length+(a.compile slots nodes.length).1.length+Bc.1.length=(nodes++new1++new2).length := by
        rw [eb,hl2]
      rw [e]
      show IdxN _ _ (Expr.add (a.subst σ) (b.subst σ))
      rw [← hexp]
      exact idxN_last _ _
    · intro m hm
      rcases mem_snoc_cases hm with hm|hm
      · rcases List.mem_append.mp hm with hm|hm
        · exact esub_add_l (hs1 m hm)
        · exact esub_add_r (hs2 m hm)
      · subst hm; rw [hexp]; exact esub_refl _
  | mul a b iha ihb =>
    intro nodes out hv hr
    simp only [VExpr.compile] at hr ⊢
    obtain ⟨mid2,h12,h3⟩ := run_split hr
    obtain ⟨mid1,h1,h2⟩ := run_split h12
    obtain ⟨new1,rfl,ia,hs1⟩ := iha nodes _ hv.1 h1
    have hl1 := run_length _ _ _ h1
    have eb : nodes.length+(a.compile slots nodes.length).1.length=(nodes++new1).length := by
      simp at hl1 ⊢; omega
    generalize hB : b.compile slots (nodes.length+(a.compile slots nodes.length).1.length)=Bc at h2 h3 ⊢
    rw [eb] at hB
    rw [← hB] at h2
    obtain ⟨new2,rfl,ib,hs2⟩ := ihb (nodes++new1) _
      (VExpr.AllVars.mono (fun i h => idx_extend h new1) _ hv.2) h2
    rw [hB] at ib h2
    obtain ⟨n,hn,rfl⟩ := run_single h3
    have hl2 := run_length _ _ _ h2
    have ia' := idx_extend ia new2
    have hexp : n.expression=Expr.mul (a.subst σ) (b.subst σ) := instr_mul ia' ib hn
    refine ⟨new1++new2++[n],by simp,?_,?_⟩
    · have e : nodes.length+(a.compile slots nodes.length).1.length+Bc.1.length=(nodes++new1++new2).length := by
        rw [eb,hl2]
      rw [e]
      show IdxN _ _ (Expr.mul (a.subst σ) (b.subst σ))
      rw [← hexp]
      exact idxN_last _ _
    · intro m hm
      rcases mem_snoc_cases hm with hm|hm
      · rcases List.mem_append.mp hm with hm|hm
        · exact esub_mul_l (hs1 m hm)
        · exact esub_mul_r (hs2 m hm)
      · subst hm; rw [hexp]; exact esub_refl _

/-- **Every register emitted by a compiled template list is a subterm of one template value.** -/
theorem compileList_sub (slots : Nat → Nat) (σ : Nat → Expr) : ∀ (ts : List VExpr) (nodes out : List Node),
    (∀ t, t∈ts → t.AllVars (fun i => IdxN nodes (slots i) (σ i))) →
    SectionC.CircuitProgram.run nodes (compileList slots ts nodes.length).1=some out →
    ∃ new, out=nodes++new ∧ ∀ m, m∈new → ∃ t, t∈ts ∧ ESub m.expression (t.subst σ) := by
  intro ts
  induction ts with
  | nil =>
    intro nodes out _ hr
    simp only [compileList,SectionC.CircuitProgram.run,Option.some.injEq] at hr
    subst hr
    exact ⟨[],by simp,by simp⟩
  | cons t ts ih =>
    intro nodes out hv hr
    obtain ⟨mid,h1,h2⟩ := run_split hr
    obtain ⟨new1,rfl,_,hs1⟩ := compile_sub slots σ t nodes _ (hv t (by simp)) h1
    have hl := run_length _ _ _ h1
    have eb : nodes.length+(t.compile slots nodes.length).1.length=(nodes++new1).length := by
      simp at hl ⊢; omega
    rw [eb] at h2
    obtain ⟨new2,rfl,hs2⟩ := ih (nodes++new1) _
      (fun u hu => VExpr.AllVars.mono (fun i h => idx_extend h new1) _ (hv u (by simp [hu]))) h2
    refine ⟨new1++new2,by simp,?_⟩
    intro m hm
    rcases List.mem_append.mp hm with hm|hm
    · exact ⟨t,by simp,hs1 m hm⟩
    · obtain ⟨u,hu,hs⟩ := hs2 m hm
      exact ⟨u,by simp [hu],hs⟩

end ConvexUnfolding.SectionI.Reg
