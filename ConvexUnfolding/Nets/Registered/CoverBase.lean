module

public import ConvexUnfolding.Nets.Registered.FitConv
public import ConvexUnfolding.Nets.Registered.CoreAssembly4
public import ConvexUnfolding.Nets.Registered.Specs
public import ConvexUnfolding.Nets.Body.RegFinal

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Coverage foundations: subterms, size conversions, uniqueness of represented programs

Module `ConvexUnfolding.Nets.Registered.CoverBase`.

Proved here (all generic, nothing about the actual construction):
* `ESub a e`: `a` is a (reflexive, transitive) subterm of `e`; `esub_refl`, `esub_trans`,
  `allSub_esub` (CON's `Expr.AllSub P e` gives `P a` for every subterm `a`), `allSub_of_esub`;
* the `annSize`/`AnnFit`/`JetsFit` conversion (analogue of `regBound_nodesFit`):
  `oSize_le`, **`annSize_le`** (`UB a U → annSize a ≤ 2·ratBits jv + 2·ratBits js + 4·U + 3`),
  `annFit_of_bound`, `jetsFit_of_annFit`, `nodesFit_of_bound`;
* uniqueness: `represents_unique`, `instrRep_unique`, `progRel_unique`, `encodeList_inj`, and
  **`circuitsRep_nodes`**: if a word is `pairWords (encodeList ws) (encodeList fws)` with
  `ListRel InstrRep ws p` and `run [] p = some nodes`, then every `CircuitsRep` of that word has
  exactly the nodes `nodes`;
* `run_mem_correct`: every node of `run [] p` is `Correct`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionI.Interface (W)

/-! ## Subterms -/

/-- `a` is a subterm of `e` (reflexive). -/
def ESub (a : Expr) : Expr → Prop
  | .const q => a=.const q
  | .param => a=.param
  | .neg x => a=.neg x ∨ ESub a x
  | .add x y => a=.add x y ∨ ESub a x ∨ ESub a y
  | .mul x y => a=.mul x y ∨ ESub a x ∨ ESub a y
  | .inv x => a=.inv x ∨ ESub a x

theorem esub_refl : ∀ e : Expr, ESub e e
  | .const _ => rfl
  | .param => rfl
  | .neg _ => Or.inl rfl
  | .add _ _ => Or.inl rfl
  | .mul _ _ => Or.inl rfl
  | .inv _ => Or.inl rfl

theorem esub_neg {a x : Expr} (h : ESub a x) : ESub a (.neg x) := Or.inr h
theorem esub_add_l {a x y : Expr} (h : ESub a x) : ESub a (.add x y) := Or.inr (Or.inl h)
theorem esub_add_r {a x y : Expr} (h : ESub a y) : ESub a (.add x y) := Or.inr (Or.inr h)
theorem esub_mul_l {a x y : Expr} (h : ESub a x) : ESub a (.mul x y) := Or.inr (Or.inl h)
theorem esub_mul_r {a x y : Expr} (h : ESub a y) : ESub a (.mul x y) := Or.inr (Or.inr h)
theorem esub_inv {a x : Expr} (h : ESub a x) : ESub a (.inv x) := Or.inr h

theorem esub_trans {a b : Expr} (hab : ESub a b) : ∀ {c : Expr}, ESub b c → ESub a c
  | .const _, h => by cases h; exact hab
  | .param, h => by cases h; exact hab
  | .neg x, h => by
    rcases h with h|h
    · cases h; exact hab
    · exact esub_neg (esub_trans hab h)
  | .add x y, h => by
    rcases h with h|h|h
    · cases h; exact hab
    · exact esub_add_l (esub_trans hab h)
    · exact esub_add_r (esub_trans hab h)
  | .mul x y, h => by
    rcases h with h|h|h
    · cases h; exact hab
    · exact esub_mul_l (esub_trans hab h)
    · exact esub_mul_r (esub_trans hab h)
  | .inv x, h => by
    rcases h with h|h
    · cases h; exact hab
    · exact esub_inv (esub_trans hab h)

/-- CON's `AllSub` reaches every subterm. -/
theorem allSub_esub {P : Expr → Prop} {a : Expr} : ∀ {e : Expr}, Con.Expr.AllSub P e → ESub a e → P a
  | .const _, h, hs => by cases hs; exact h
  | .param, h, hs => by cases hs; exact h
  | .neg _, h, hs => by
    rcases hs with hs|hs
    · cases hs; exact h.1
    · exact allSub_esub h.2 hs
  | .add _ _, h, hs => by
    rcases hs with hs|hs|hs
    · cases hs; exact h.1
    · exact allSub_esub h.2.1 hs
    · exact allSub_esub h.2.2 hs
  | .mul _ _, h, hs => by
    rcases hs with hs|hs|hs
    · cases hs; exact h.1
    · exact allSub_esub h.2.1 hs
    · exact allSub_esub h.2.2 hs
  | .inv _, h, hs => by
    rcases hs with hs|hs
    · cases hs; exact h.1
    · exact allSub_esub h.2 hs

/-- Conversely, a property of every subterm is an `AllSub`. -/
theorem allSub_of_esub {P : Expr → Prop} : ∀ {e : Expr}, (∀ a, ESub a e → P a) → Con.Expr.AllSub P e
  | .const _, h => h _ (esub_refl _)
  | .param, h => h _ (esub_refl _)
  | .neg _, h => ⟨h _ (esub_refl _),allSub_of_esub fun a ha => h a (esub_neg ha)⟩
  | .add _ _, h => ⟨h _ (esub_refl _),allSub_of_esub fun a ha => h a (esub_add_l ha),
      allSub_of_esub fun a ha => h a (esub_add_r ha)⟩
  | .mul _ _, h => ⟨h _ (esub_refl _),allSub_of_esub fun a ha => h a (esub_mul_l ha),
      allSub_of_esub fun a ha => h a (esub_mul_r ha)⟩
  | .inv _, h => ⟨h _ (esub_refl _),allSub_of_esub fun a ha => h a (esub_inv ha)⟩

/-! ## `annSize` / `AnnFit` / `JetsFit` conversion -/

theorem natBits_length_le (n : Nat) : (natBits n).length≤n := by
  rw [natBits_length]; exact ReliefSelection.bitLength_le_self n

theorem oSize_le (o : Option Nat) (U : Nat) (h : Con.MLe o (some U)) : Reg2.oSize o≤U+1 := by
  cases o with
  | none => exact Nat.zero_le _
  | some k =>
    have hk : k≤U := h
    have := natBits_length_le k
    show (natBits k).length+1≤U+1
    omega

theorem annSize_eq (a : SectionC.AnalyticCircuit.Annotation) :
    Reg2.annSize a=ratSize a.jet.value+ratSize a.jet.slope+Reg2.oSize a.bounds.value+
      Reg2.oSize a.bounds.first+Reg2.oSize a.bounds.second+(natBits a.domain).length := rfl

/-- **`annSize` from CON's annotation bound `UB` and the two jet bit bounds.** -/
theorem annSize_le (a : SectionC.AnalyticCircuit.Annotation) (U : Nat) (h : Con.UB a U) :
    Reg2.annSize a≤2*Con.ratBits a.jet.value+2*Con.ratBits a.jet.slope+4*U+3 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [annSize_eq]
  have e1 := ratSize_le a.jet.value
  have e2 := ratSize_le a.jet.slope
  have e3 := oSize_le _ U h1
  have e4 := oSize_le _ U h2
  have e5 := oSize_le _ U h3
  have e6 := natBits_length_le a.domain
  omega

theorem annFit_of_bound (B : W) (nodes : List Node) (b : Nat) (hb : b≤B.length)
    (h : ∀ (i : Nat) (n : Node), nodes[i]?=some n → Reg2.annSize n.annotation≤b) : Reg2.AnnFit B nodes :=
  fun i n hn => Nat.le_trans (h i n hn) hb

theorem jetsFit_of_annFit {B : W} {nodes : List Node} (h : Reg2.AnnFit B nodes) : JetsFit B nodes := by
  intro i n hn
  have := h i n hn
  rw [annSize_eq] at this
  constructor <;> omega

theorem nodesFit_of_bound (B : W) (nodes : List Node) (u : Rat) (b : Nat) (hb : 2*b≤B.length)
    (h : ∀ (i : Nat) (n : Node), nodes[i]?=some n →
      Con.ratBits (SectionC.PointwiseEvaluation.value u n.expression)≤b) : NodesFit B nodes u :=
  regBound_nodesFit B nodes u b hb h

/-! ## Uniqueness of represented programs -/

theorem pairWords_inj {a b c d : W} (h : pairWords a b=pairWords c d) : a=c ∧ b=d := by
  have h1 := congrArg firstWord h
  have h2 := congrArg secondWord h
  simp only [firstWord_pair,secondWord_pair] at h1 h2
  exact ⟨h1,h2⟩

theorem represents_unique {x : W} {q q' : Rat} (h : Represents x q) (h' : Represents x q') : q=q' := by
  obtain ⟨s,n,d,rfl,_,rfl⟩ := h
  obtain ⟨s',n',d',he,_,rfl⟩ := h'
  obtain ⟨e1,e2⟩ := pairWords_inj he
  obtain ⟨e3,e4⟩ := pairWords_inj e2
  have e5 : s=s' := by simpa using e1
  subst e5; subst e3; subst e4; rfl

theorem natBits_inj {a b : Nat} (h : natBits a=natBits b) : a=b := by
  rw [← natBits_value a,← natBits_value b,h]

/-- Tag of an instruction (the first component of its word). -/
def itag : Instruction → Nat
  | .constant _ => 0
  | .parameter => 1
  | .negate _ => 2
  | .add _ _ => 3
  | .multiply _ _ => 4
  | .inverse _ => 5

theorem instrRep_first {w : W} {i : Instruction} (h : InstrRep w i) : firstWord w=natBits (itag i) := by
  cases i with
  | constant q => obtain ⟨r,rfl,_⟩ := h; rw [firstWord_pair]; rfl
  | parameter => have h' : w=pairWords (natBits 1) [] := h; rw [h',firstWord_pair]; rfl
  | negate a => obtain ⟨aw,rfl,_⟩ := h; rw [firstWord_pair]; rfl
  | add a b => obtain ⟨aw,bw,rfl,_,_⟩ := h; rw [firstWord_pair]; rfl
  | multiply a b => obtain ⟨aw,bw,rfl,_,_⟩ := h; rw [firstWord_pair]; rfl
  | inverse a => obtain ⟨aw,rfl,_⟩ := h; rw [firstWord_pair]; rfl

theorem instrRep_unique {w : W} {i j : Instruction} (hi : InstrRep w i) (hj : InstrRep w j) : i=j := by
  have t := natBits_inj ((instrRep_first hi).symm.trans (instrRep_first hj))
  cases i <;> cases j <;> simp only [itag] at t <;> (try omega)
  · obtain ⟨r,rfl,hr⟩ := hi
    obtain ⟨r',he,hr'⟩ := hj
    rw [(pairWords_inj he).2] at hr
    rw [represents_unique hr hr']
  · rfl
  · obtain ⟨aw,rfl,ha⟩ := hi
    obtain ⟨aw',he,ha'⟩ := hj
    rw [(pairWords_inj he).2] at ha
    rw [← ha,← ha']
  · obtain ⟨aw,bw,rfl,ha,hb⟩ := hi
    obtain ⟨aw',bw',he,ha',hb'⟩ := hj
    obtain ⟨e3,e4⟩ := pairWords_inj (pairWords_inj he).2
    rw [e3] at ha; rw [e4] at hb
    rw [← ha,← ha',← hb,← hb']
  · obtain ⟨aw,bw,rfl,ha,hb⟩ := hi
    obtain ⟨aw',bw',he,ha',hb'⟩ := hj
    obtain ⟨e3,e4⟩ := pairWords_inj (pairWords_inj he).2
    rw [e3] at ha; rw [e4] at hb
    rw [← ha,← ha',← hb,← hb']
  · obtain ⟨aw,rfl,ha⟩ := hi
    obtain ⟨aw',he,ha'⟩ := hj
    rw [(pairWords_inj he).2] at ha
    rw [← ha,← ha']

theorem progRel_unique : ∀ {ws : List W} {p p' : List Instruction},
    ListRel InstrRep ws p → ListRel InstrRep ws p' → p=p'
  | _,_,_,.nil,.nil => rfl
  | _,_,_,.cons h t,.cons h' t' => by rw [instrRep_unique h h',progRel_unique t t']

theorem encodeList_inj : ∀ {ws ws' : List W}, encodeList ws=encodeList ws' → ws=ws'
  | [],[],_ => rfl
  | [],_::_,h => absurd h.symm (SectionF.RegisteredListFold.pairWords_ne_nil _ _)
  | _::_,[],h => absurd h (SectionF.RegisteredListFold.pairWords_ne_nil _ _)
  | _::_,_::_,h => by
    obtain ⟨e1,e2⟩ := pairWords_inj h
    rw [e1,encodeList_inj e2]

/-- **The nodes of a `CircuitsRep` are those of the represented program.** -/
theorem circuitsRep_nodes {w : W} {ws fws : List W} {p : List Instruction} {nodes nodes' : List Node}
    {fs : List SectionC.LiteralStellarBirth.EFacet} (hw : w=pairWords (encodeList ws) (encodeList fws))
    (hp : ListRel InstrRep ws p) (hr : SectionC.CircuitProgram.run [] p=some nodes)
    (hc : CircuitsRep w nodes' fs) : nodes'=nodes := by
  obtain ⟨p',pw,fws',hw',⟨ws',hpw,hrel⟩,hr',_⟩ := hc
  rw [hw] at hw'
  obtain ⟨e1,_⟩ := pairWords_inj hw'
  rw [hpw] at e1
  have e2 := encodeList_inj e1
  subst e2
  have e3 := progRel_unique hp hrel
  subst e3
  exact Option.some.inj (hr'.symm.trans hr)

theorem run_mem_correct {p : List Instruction} {nodes : List Node}
    (hr : SectionC.CircuitProgram.run [] p=some nodes) : ∀ n, n∈nodes → n.Correct :=
  SectionC.CircuitProgram.run_correct [] p nodes (by simp) hr

end ConvexUnfolding.SectionI.Reg
