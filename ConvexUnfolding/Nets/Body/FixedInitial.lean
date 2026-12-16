module

public import ConvexUnfolding.Nets.Body.FixedInduction
public import ConvexUnfolding.Nets.Body.AbsBench
public import ConvexUnfolding.Polyhedron.MacroRawStellarConstruction
public import ConvexUnfolding.Nets.FixedSupport.ReliefBox

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Initial data of the fixed history and `FixedPartBound`

Module `ConvexUnfolding.Nets.Body.FixedInitial`, namespace
`ConvexUnfolding.SectionI.Con`.

Constants: `U0C = 104,561,105`, `Xd0C = XbC = 2^144`.

Small kernel checks (`decide +kernel`):
* `macro_table_ub`: every entry of CON's certified macro table (`AbsBench.macroLook`, 1,619 registers)
  has majorant exponents and domain `≤ U0C`;
* `macro_area_checked`: the 24 macro facets have reference area `≥ 2^-144`;
* `coef_checked`: the 71 extracted barycentric coefficient triples and the fallback `thirds` have entries
  `≥ 2^-144` and magnitude exponent `≤ 1`;
* `template_checked`: the 68 template reliefs have `|ρ| ≤ 1`.

Proved:
* `macro_initial`: every macro facet satisfies `BInv U0C Xd0C`;
* `relief_rabs`: on every valid word and `0 ≤ xi ≤ 1`, every fixed relief has `|relief k| ≤ 2`
  (from S's `relief_spec`, i.e. the Theorem A box);
* `fixed_actions_ok`: every fixed action is `ActOK U0C XbC`;
* **`fixed_part_bound`**: `FixedPartBound (Dof U X) U` with `U = Useq U0C (fixedR Xd0C XbC) 887`,
  `X = Xd0C·XbC^887` (closed forms, never evaluated), and `fixed_part_bound_exists : ∃ D E, FixedPartBound D E`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.CyclicHistory ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.FixedGuardConstruction
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## Constants -/

def U0C : Nat := 104561105
def Xd0C : Nat := 22300745198530623141535718272648361505980416
def XbC : Nat := 22300745198530623141535718272648361505980416

/-! ## Macro facets -/

/-- Uniform bound check of an abstract annotation. -/
def absUB (A : AbsAnn) (B : Nat) : Bool :=
  mleB A.bounds.value (some B) && mleB A.bounds.first (some B) && mleB A.bounds.second (some B) &&
    decide (A.domain≤B)

theorem ub_of_covers (A : AbsAnn) (a : Annotation) (B : Nat) (hc : Covers A a) (h : absUB A B=true) :
    UB a B := by
  simp only [absUB,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  exact ⟨mle_trans hc.2.1.1 ((mleB_iff _ _).mp h1),mle_trans hc.2.1.2.1 ((mleB_iff _ _).mp h2),
    mle_trans hc.2.1.2.2 ((mleB_iff _ _).mp h3),Nat.le_trans hc.2.2 h4⟩

theorem macro_table_ub : (List.range 1619).all (fun i => absUB (macroLook i) 104561105)=true := by
  decide +kernel

theorem macro_area_checked :
    (MacroCircuitData.facets MacroCircuitData.proposedTrace).all
      (fun f => decide (1≤(22300745198530623141535718272648361505980416:Rat)*(StellarHistoryJet.area f).value))=true := by
  decide +kernel

theorem macro_program_length : MacroCircuitData.program.length=1619 := by decide +kernel

/-- Every register expression of the macro run is bounded by `U0C`. -/
theorem macro_regs (env : List Node) (hrun : run [] MacroCircuitData.program=some env) :
    ∀ i, ∃ a, annotate (MacroCircuitLift.expressionAt env i)=some a ∧ UB a U0C := by
  obtain ⟨out,hr,hl,hc,hann⟩ := tableOK_annotate noSym (fun _ => 0) (fun _ => covers_exact _) macroLook _
    macro_table_ok
  have hmap : (MacroCircuitData.program.map SInstr.ins).map (SInstr.inst fun _ => 0)=
      MacroCircuitData.program := by
    rw [List.map_map]; exact List.map_id' _
  rw [hmap] at hr
  have e : env=out := Option.some.inj (hrun.symm.trans hr)
  subst e
  have hlen : env.length=1619 := by rw [hl,List.length_map,macro_program_length]
  have hck := List.all_eq_true.mp macro_table_ub
  intro i
  by_cases hi : i<env.length
  · have hx : MacroCircuitLift.expressionAt env i=(env[i]'hi).expression := by
      unfold MacroCircuitLift.expressionAt; rw [List.getElem?_eq_getElem hi]; rfl
    rw [hx]
    refine ⟨_,hann _ (List.getElem_mem hi),ub_of_covers _ _ _ (hc i hi) ?_⟩
    exact hck i (List.mem_range.mpr (by omega))
  · have hx : MacroCircuitLift.expressionAt env i=.const 0 := by
      unfold MacroCircuitLift.expressionAt; rw [List.getElem?_eq_none (by omega)]; rfl
    rw [hx]
    exact ⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩

/-- A register expression or the constant `0`. -/
def IsReg (env : List Node) (e : Expr) : Prop := e=.const 0 ∨ ∃ i, e=MacroCircuitLift.expressionAt env i

def IsReg3 (env : List Node) (p : E3) : Prop := IsReg env p.x ∧ IsReg env p.y ∧ IsReg env p.z

theorem isReg3_expression3 (env : List Node) (ids : Nat×Nat×Nat) :
    IsReg3 env (MacroCircuitLift.expression3 env ids) :=
  ⟨Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl⟩⟩

theorem isReg3_point (env : List Node) (j : Nat) :
    IsReg3 env ((MacroCircuitLift.points env)[j]?.getD MacroCircuitLift.zeroPoint) := by
  cases hg : (MacroCircuitLift.points env)[j]? with
  | none => exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  | some p =>
    obtain ⟨ids,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
    exact isReg3_expression3 env ids

theorem macro_coords (env : List Node) :
    ∀ f, f∈MacroCircuitLift.facets env → ∀ e, e∈coordExprs f → IsReg env e := by
  intro f hf
  obtain ⟨⟨ids,n⟩,hi,he⟩ := List.mem_map.mp hf
  cases he
  obtain ⟨nids,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hi).2
  have h0 := isReg3_point env ids.1
  have h1 := isReg3_point env ids.2.1
  have h2 := isReg3_point env ids.2.2
  have hn := isReg3_expression3 env nids
  intro e he
  simp only [coordExprs,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2
  · exact h2.1
  · exact h2.2.1
  · exact h2.2.2
  · exact hn.1
  · exact hn.2.1
  · exact hn.2.2

/-- **The 24 macro facets satisfy the initial invariant.** -/
theorem macro_initial (env : List Node) (hrun : run [] MacroCircuitData.program=some env) :
    ∀ f, f∈MacroCircuitLift.facets env → BInv U0C Xd0C f := by
  obtain ⟨env',hr',hj,hor⟩ := MacroRawStellarConstruction.macro_execution
  have e : env'=env := Option.some.inj (hr'.symm.trans hrun)
  subst e
  have hc := run_correct [] _ env' (by simp) hr'
  have hregs := macro_regs env' hrun
  have harea := List.all_eq_true.mp macro_area_checked
  intro f hf
  refine ⟨hor f hf,?_,?_⟩
  · have hm : f.jet∈MacroCircuitData.facets MacroCircuitData.proposedTrace := by
      rw [←hj,←MacroCircuitLift.facets_jets env' hc]; exact List.mem_map.mpr ⟨f,hf,rfl⟩
    rw [area_jet]
    exact of_decide_eq_true (harea _ hm)
  · intro e he
    rcases macro_coords env' f hf e he with h|⟨i,h⟩
    · rw [h]; exact ⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩
    · rw [h]; exact hregs i

/-! ## Coefficients -/

/-- The coefficient conditions. -/
def CoefP (c : Coefficients) : Prop :=
  1≤(XbC:Rat)*c.b0 ∧ 1≤(XbC:Rat)*c.b1 ∧ 1≤(XbC:Rat)*c.b2 ∧ (magnitudeExponent c.b0).getD 0≤1 ∧
    (magnitudeExponent c.b1).getD 0≤1 ∧ (magnitudeExponent c.b2).getD 0≤1

theorem coef_checked :
    (coefficients.all fun c => decide (1≤(22300745198530623141535718272648361505980416:Rat)*c.b0 ∧
      1≤(22300745198530623141535718272648361505980416:Rat)*c.b1 ∧
      1≤(22300745198530623141535718272648361505980416:Rat)*c.b2 ∧ (magnitudeExponent c.b0).getD 0≤1 ∧
      (magnitudeExponent c.b1).getD 0≤1 ∧ (magnitudeExponent c.b2).getD 0≤1))=true := by
  decide +kernel

theorem thirds_checked : CoefP thirds := by
  unfold CoefP XbC thirds; decide +kernel

theorem coefP_swap (c : Coefficients) (h : CoefP c) : CoefP c.swap := by
  obtain ⟨h0,h1,h2,m0,m1,m2⟩ := h
  exact ⟨h0,h2,h1,m0,m2,m1⟩

theorem coefP_at (i : Nat) (sw : Bool) : CoefP (coefficientAt coefficients i sw) := by
  have hc := List.all_eq_true.mp coef_checked
  have h : CoefP (coefficients[i]?.getD thirds) := by
    cases he : coefficients[i]? with
    | none => exact thirds_checked
    | some c =>
      have h' := of_decide_eq_true (hc c (List.mem_of_getElem? he))
      exact h'
  unfold coefficientAt
  cases sw with
  | false => exact h
  | true => exact coefP_swap _ h

theorem actions_birth (cs : List Coefficients) (relief : Nat → Rat) :
    ∀ (k : Nat) (rs : List Recipe) (a : Action), a∈actions cs relief k rs →
      ∃ i sw j, a.birth=(coefficientAt cs i sw).birth (relief j)
  | _, [], a, ha => by simp [actions] at ha
  | k, r::rs, a, ha => by
    simp only [actions,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact ⟨_,_,_,rfl⟩
    · exact actions_birth cs relief (k+1) rs a ha

/-! ## Reliefs on the Theorem A box -/

theorem rabs_mul (a b : Rat) : rabs (a*b)=rabs a*rabs b := by
  by_cases ha : 0≤a
  · have hr : rabs a=a := by unfold rabs; simp [ha]
    rw [rabs_mul_nonneg a b ha,hr]
  · have hn : 0≤ -a := by grind
    have e : a*b= -((-a)*b) := by grind
    have hr : rabs a= -a := by unfold rabs; simp [ha]
    rw [e,rabs_neg,rabs_mul_nonneg _ _ hn,hr]

theorem rabs_add_le (a b : Rat) : rabs (a+b)≤rabs a+rabs b := by
  unfold rabs
  by_cases ha : 0≤a <;> by_cases hb : 0≤b <;> by_cases hab : 0≤a+b <;>
    simp only [ha,hb,hab,ite_true,ite_false] <;> grind

theorem rabs_le_of (q B : Rat) (h0 : -B≤q) (h1 : q≤B) : rabs q≤B := by
  unfold rabs; by_cases h : 0≤q <;> simp only [h,ite_true,ite_false] <;> grind

theorem unit_div (s : Rat) (n : Nat) (h0 : 0≤s) (h1 : s≤1) : 0≤s/power n ∧ s/power n≤1 := by
  refine ⟨?_,?_⟩
  · rw [Rat.div_def]; exact Rat.mul_nonneg h0 (Rat.le_of_lt (Rat.inv_pos.mpr (power_pos n)))
  · have hp := power_one_le n
    by_cases hlt : 1<s/power n
    · have := (Rat.lt_div_iff (power_pos n)).mp hlt
      grind
    · grind

theorem rabs_unit_div (s : Rat) (n : Nat) (h0 : 0≤s) (h1 : s≤1) : rabs (s/power n)≤1 := by
  have h := unit_div s n h0 h1
  exact rabs_le_of _ _ (by grind) h.2

theorem rabs_prod_le (r t c : Rat) (hr : rabs r≤1) (ht : rabs t≤1) (hc : rabs c≤1) :
    rabs (r*(t+c))≤2 := by
  rw [rabs_mul]
  have h1 := rabs_add_le t c
  have h2 : rabs (t+c)≤2 := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_right hr (rabs_nonneg (t+c))
  grind

theorem template_checked : (templateReliefs.all fun q => decide (rabs q≤1))=true := by decide +kernel

/-- Every fixed relief of a valid word is at most `2` in absolute value. -/
theorem relief_rabs (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (xi : Rat)
    (h0 : 0≤xi) (h1 : xi≤1) (k : Nat) : rabs (relief (srcN x) (srcT x) xi k)≤2 := by
  obtain ⟨t0,t1,t2,eps,hT,hf0,ht0,hf1,ht1,hf2,ht2,he0,he1,hx0,hx1,hrel⟩ := relief_spec x src hx xi h0 h1
  rw [hrel]
  have hTpos : (0:Rat)<(srcT x : Rat) := by grind
  have hinv : 0<(srcT x : Rat)⁻¹ := Rat.inv_pos.mpr hTpos
  have hsT : (1:Rat)/(srcT x : Rat)=(srcT x : Rat)⁻¹ := by rw [Rat.div_def,Rat.one_mul]
  have hs0 : 0≤1/(srcT x : Rat) := by rw [hsT]; exact Rat.le_of_lt hinv
  have hs1 : 1/(srcT x : Rat)≤1 := by
    have := one_le_inv (srcT x : Rat)⁻¹ hinv
    have hm : (srcT x : Rat)⁻¹*(srcT x : Rat)=1 := Rat.inv_mul_cancel _ (by grind)
    by_cases hlt : 1<(srcT x : Rat)⁻¹
    · have := Rat.mul_lt_mul_of_pos_right hlt hTpos
      grind
    · rw [hsT]; grind
  have hfn : ∀ n d : Nat, 0≤((n:Rat)/(d:Rat))/(srcT x : Rat) := by
    intro n d
    rw [Rat.div_def,Rat.div_def]
    have hd : 0≤((d:Rat))⁻¹ := by
      by_cases hd0 : d=0
      · subst hd0; simp
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hd0))
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg) hd) (Rat.le_of_lt hinv)
  have ht0' : 0≤t0 := Rat.le_trans (hfn _ _) hf0
  have ht1' : 0≤t1 := Rat.le_trans (hfn _ _) hf1
  have ht2' : 0≤t2 := Rat.le_trans (hfn _ _) hf2
  have hbase : ∀ t : Rat, 0≤t → t<1/2 → rabs (t/power 350)≤2 := by
    intro t ha hb
    have := rabs_unit_div t 350 ha (by grind)
    grind
  unfold SectionH.FixedSupport.boxRelief literalReliefs
  by_cases hk : k<884
  · simp only [hk,ite_true]
    apply rabs_prod_le
    · split
      · exact rabs_unit_div _ _ hs0 hs1
      · rw [rabs_neg]; exact rabs_unit_div _ _ hs0 hs1
    · cases hg : templateReliefs[k%68]? with
      | none => unfold rabs; decide
      | some q => exact of_decide_eq_true (List.all_eq_true.mp template_checked q (List.mem_of_getElem? hg))
    · split
      · have hp := SectionH.FixedSupport.pow_unit xi hx0 hx1 (k+1)
        have he1' : eps≤1 := Rat.le_trans he1 (unit_div 1 260 (by decide) (by decide)).2
        have hm := Rat.mul_le_mul_of_nonneg_right he1' hp.1
        have hn := Rat.mul_nonneg he0 hp.1
        apply rabs_le_of <;> grind
      · unfold rabs; decide
  · simp only [hk,ite_false]
    split
    · exact hbase _ ht0' ht0
    · split
      · exact hbase _ ht1' ht1
      · exact hbase _ ht2' ht2

/-! ## Magnitude exponents -/

theorem lt_pow_bitLength' (n : Nat) : n<2^(bitLength n) := by
  by_cases hn : n=0
  · subst hn; decide
  · rw [bitLength_positive n hn]; exact Nat.lt_log2_self

theorem bitLength_le_of_lt' (n m : Nat) (h : n<2^m) : bitLength n≤m := by
  unfold bitLength
  by_cases h0 : n=0
  · simp [h0]
  · simp only [h0,↓reduceIte]
    have := (Nat.log2_lt h0).mpr h
    omega

theorem mag_le_three (q : Rat) (h : rabs q≤2) : (magnitudeExponent q).getD 0≤3 := by
  unfold magnitudeExponent
  by_cases hq : q=0
  · simp [hq]
  · simp only [hq,ite_false,Option.getD_some]
    rw [rabs_eq_natAbs_div] at h
    have hden : (0:Rat)<q.den := by exact_mod_cast q.den_pos
    have hle : q.num.natAbs≤2*q.den := by
      by_cases hlt : 2*q.den<q.num.natAbs
      · have hc : ((2*q.den : Nat):Rat)<(q.num.natAbs : Rat) := by exact_mod_cast hlt
        have : (2:Rat)<(q.num.natAbs : Rat)/(q.den : Rat) := by
          apply (Rat.lt_div_iff hden).mpr; push_cast at hc; grind
        grind
      · omega
    have hb : bitLength q.num.natAbs≤bitLength q.den+1 := by
      apply bitLength_le_of_lt'
      have := lt_pow_bitLength' q.den
      rw [Nat.pow_succ]; omega
    omega

/-! ## The fixed actions and the bound -/

/-- **Every fixed action satisfies `ActOK U0C XbC`.** -/
theorem fixed_actions_ok (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (xi : Rat)
    (h0 : 0≤xi) (h1 : xi≤1) : ∀ a, a∈fixedActions (relief (srcN x) (srcT x) xi) → ActOK U0C XbC a := by
  intro a ha
  obtain ⟨i,sw,j,hb⟩ := actions_birth _ _ 0 _ a ha
  obtain ⟨c0,c1,c2,m0,m1,m2⟩ := coefP_at i sw
  have hm := mag_le_three _ (relief_rabs x src hx xi h0 h1 j)
  refine ⟨fixed_actions_positive _ a ha,?_,?_⟩ <;> rw [hb]
  · exact ⟨c0,c1,c2⟩
  · refine ⟨?_,?_,?_,?_⟩ <;> simp only [Coefficients.birth,U0C] <;> omega

theorem one_le_XbC : 1≤XbC := by unfold XbC; decide

/-- **The fixed part of `size_bounds`** (input-independent bounds for every reference-order fixed facet). -/
theorem fixed_part_bound :
    FixedPartBound (Dof (Useq U0C (fixedR Xd0C XbC) 887) (Xd0C*XbC^887)) (Useq U0C (fixedR Xd0C XbC) 887) :=
  fixedPartBound_of_data U0C Xd0C XbC one_le_XbC macro_initial fixed_actions_ok

theorem fixed_part_bound_exists : ∃ D E, FixedPartBound D E := ⟨_,_,fixed_part_bound⟩

end ConvexUnfolding.SectionI.Con
