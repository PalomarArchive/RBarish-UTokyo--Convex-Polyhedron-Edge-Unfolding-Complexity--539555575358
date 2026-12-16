module

public import ConvexUnfolding.Nets.Body.FixedBridge
public import ConvexUnfolding.Nets.FixedSupport.FixedSupportAssembly
public import ConvexUnfolding.Nets.Heights.Schedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Module `ConvexUnfolding.Nets.Heights.FixedDen`, namespace
`ConvexUnfolding.SectionI.SizeBounds`.

* `fixed_corner_forms`: for every relief of the Theorem A box form and every `0 ≤ ξ ≤ 1`, every
  reference corner of every facet of the actual fixed history output is `HForm.eval` of a symbolic
  corner related (`CornerRel`) to a record of the certified vertex table `Cert.vtab`
  (via the inherited `height_decomposition` and `formRun_rel`).
* `formRun_zero_d`: at `ξ = 0` the perturbation component `d` of every symbolic corner is `0`.
* Kernel facts on the table (`dh_split`, `oddDh_lt`, `vtab_divOK`): `dh = 2^1096·oddDh` with
  `oddDh < 2^240`, every `h0` numerator is divisible by `2^658`, every `b_i` numerator by `2^746`.
* **`fixed_heights_den`** (the statement HGT consumes): with
  `fixedDen T := oddDh · T · 2^(2048 + 8·bitLength T)`, every fixed reference height of the
  preliminary-relief history (`relief N T 0`, i.e. `Con.preliminary`) times `fixedDen T` is an
  integer, and **`fixedDen_le`**: `fixedDen T ≤ 2^(9·bitLength T + 2288)`, i.e.
  `log2 D_T ≤ 9·LT + 2288` (`C_D = 2288`; the script range for the true lcm is `[2284, 2287]`).
* `preliminary_fixed_heights_den`: the same for every fixed facet of `o` with
  `Con.preliminary x = some o` (corner jet values at `0`, which are `Con.refPoint` values).

Proved: everything stated, no hypotheses beyond the displayed ones. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.CyclicHistory ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionI.ReliefSelection (baselineRelief baselinePrecision boxCoord baselineRelief_dyadic
  reliefEpsilon)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## Integers -/

/-- `q` is an integer. -/
def IsInt (q : Rat) : Prop := ∃ n : Int, q=(n : Rat)

theorem isInt_add {a b : Rat} (ha : IsInt a) (hb : IsInt b) : IsInt (a+b) := by
  obtain ⟨m,rfl⟩ := ha; obtain ⟨n,rfl⟩ := hb; exact ⟨m+n,by rw [Rat.intCast_add]⟩

theorem isInt_mul {a b : Rat} (ha : IsInt a) (hb : IsInt b) : IsInt (a*b) := by
  obtain ⟨m,rfl⟩ := ha; obtain ⟨n,rfl⟩ := hb; exact ⟨m*n,by rw [Rat.intCast_mul]⟩

theorem isInt_int (n : Int) : IsInt (n : Rat) := ⟨n,rfl⟩

theorem isInt_nat (n : Nat) : IsInt (n : Rat) := ⟨n,by rw [Rat.intCast_natCast]⟩

/-! ## Membership through `Rel2` -/

theorem rel2_mem {α β : Type} (P : α → β → Prop) (as : List α) (bs : List β) (h : Rel2 P as bs)
    (a : α) (ha : a∈as) : ∃ b, P a b := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨b,_,hb⟩ := rel2_get_left P as bs i _ h (List.getElem?_eq_getElem hi)
  exact ⟨b,hb⟩

/-! ## Symbolic corners of the actual fixed history -/

/-- **Every fixed reference corner is a table-related symbolic corner, evaluated at the box point.** -/
theorem fixed_corner_forms (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (t3 t0 t1 t2 eps xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions (boxRelief t3 t0 t1 t2 eps xi))=some out) :
    ∃ outx, formRun xi=some outx ∧ ∀ f, f∈out → ∃ F, F∈outx ∧
      refFacet f=F.map (HForm.eval t3 t0 t1 t2 eps) ∧ ∃ va vb vc, va∈vtab ∧ vb∈vtab ∧ vc∈vtab ∧
        CornerRel glob F.p0 va ∧ CornerRel glob F.p1 vb ∧ CornerRel glob F.p2 vc := by
  obtain ⟨outx,_,hx,_,hmap,_,_⟩ := height_decomposition env hrun t3 t0 t1 t2 eps xi hxi0 hxi1 out hh
  obtain ⟨out',hx',hrel⟩ := formRun_rel glob vtab macro_ok births_ok xi hxi0 hxi1
  have e : out'=outx := Option.some.inj (hx'.symm.trans hx)
  subst e
  refine ⟨out',hx,fun f hf => ?_⟩
  have hm : refFacet f∈out'.map (RFacet.map (HForm.eval t3 t0 t1 t2 eps)) := by
    rw [←hmap]; exact List.mem_map_of_mem hf
  obtain ⟨F,hF,hFe⟩ := List.mem_map.mp hm
  obtain ⟨t,va,vb,vc,ha,hb,hc,r0,r1,r2⟩ := rel2_mem _ _ _ hrel F hF
  exact ⟨F,hF,hFe.symm,va,vb,vc,List.mem_of_getElem? ha,List.mem_of_getElem? hb,List.mem_of_getElem? hc,
    r0,r1,r2⟩

/-- At `ξ = 0` every perturbation component vanishes. -/
theorem formRun_zero_d (outx : List (RFacet HForm)) (hx : formRun 0=some outx) :
    ∀ F, F∈outx → F.All (fun z => z.d=0) := by
  apply rhist_forall formAp (fun z => z.d=0) _ macroForm (planItems (unitForm 0)) outx
  · intro f hf
    unfold macroForm at hf
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨rfl,rfl,rfl⟩
  · intro it hit
    obtain ⟨p0,p1,p2,j,hj⟩ := planItemsFrom_positive (unitForm 0) 0 plan it hit
    refine ⟨p0,p1,p2,?_⟩
    rw [hj]
    show pertUnit 0 j=0
    unfold pertUnit
    split
    · split
      · rw [Rat.pow_succ,Rat.mul_zero]
      · rfl
    · rfl
  · exact hx
  · intro b0 b1 b2 z0 z1 z2 r _ _ _ h0 h1 h2 hr
    show b0*z0.d+b1*z1.d+b2*z2.d+r.d=0
    rw [h0,h1,h2,hr,Rat.mul_zero,Rat.mul_zero,Rat.mul_zero,Rat.add_zero,Rat.add_zero,Rat.add_zero]

/-! ## Kernel facts on the certified table -/

/-- The odd part of the table's height denominator. -/
def oddDh : Nat := glob.dh/2^1096

theorem dh_split : glob.dh=2^1096*oddDh := by decide +kernel

theorem oddDh_lt : oddDh<2^240 := by decide +kernel

/-- Divisibility of the height numerators of one record. -/
def divOK (v : VRec) : Bool :=
  v.h0.val%2^658==0 && v.b0.val%2^746==0 && v.b1.val%2^746==0 && v.b2.val%2^746==0

theorem vtab_divOK : vtab.all divOK=true := by decide +kernel

theorem divOK_of_mem (v : VRec) (hv : v∈vtab) :
    (2^658 : Int)∣v.h0.val ∧ (2^746 : Int)∣v.b0.val ∧ (2^746 : Int)∣v.b1.val ∧ (2^746 : Int)∣v.b2.val := by
  have h := List.all_eq_true.mp vtab_divOK v hv
  simp only [divOK,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨Int.dvd_of_emod_eq_zero h.1.1.1,Int.dvd_of_emod_eq_zero h.1.1.2,Int.dvd_of_emod_eq_zero h.1.2,
    Int.dvd_of_emod_eq_zero h.2⟩

/-! ## The denominator -/

/-- `D_T`: a common denominator of all fixed reference heights at the preliminary relief. -/
def fixedDen (T : Nat) : Nat := oddDh*T*2^(baselinePrecision T)

/-- **`log2 D_T ≤ 9·LT + 2288`.** -/
theorem fixedDen_le (T : Nat) : fixedDen T≤2^(9*bitLength T+2288) := by
  unfold fixedDen baselinePrecision
  have h1 := Nat.le_of_lt oddDh_lt
  have h2 := bitLength_upper T
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.le_refl (2^(2048+8*bitLength T)))
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  rw [←Nat.pow_add,←Nat.pow_add]
  congr 1; omega

theorem fixedDen_pos (T : Nat) (hT : 1≤T) : 0<fixedDen T := by
  unfold fixedDen
  have : 0<oddDh := by unfold oddDh; decide +kernel
  exact Nat.mul_pos (Nat.mul_pos this hT) (Nat.two_pow_pos _)

/-- Pure algebra of one height. -/
theorem height_den_alg (z : HForm) (hd : z.d=0) (eps : Rat) (kh G0 k0 k1 k2 : Int) (s0 s1 s2 : Nat)
    (T o R P1 S P2 K P : Rat) (hT : T≠0) (hP : P≠0) (hRP : P=R*P1) (hSP : P=S*P2)
    (hh : z.h0*(R*o)=kh) (hg : z.g*(S*o)=G0) (h0' : z.b0*(K*o)=k0) (h1' : z.b1*(K*o)=k1)
    (h2' : z.b2*(K*o)=k2) :
    HForm.eval (1/T) (s0/P*K) (s1/P*K) (s2/P*K) eps z*(o*T*P)=
      kh*T*P1+G0*P2+s0*k0*T+s1*k1*T+s2*k2*T := by
  unfold HForm.eval
  rw [hd,←hh,←hg,←h0',←h1',←h2',hRP]
  rw [hRP] at hP
  have hP1 : P1≠0 := fun h => hP (by rw [h,Rat.mul_zero])
  have hR : R≠0 := fun h => hP (by rw [h,Rat.zero_mul])
  rw [hRP] at hSP
  grind

theorem cancel_pow (h0 o D V : Rat) (k : Int) (c R : Rat) (hc : c≠0) (hD : D=c*(R*o)) (hV : V=c*k)
    (h : h0*D=V) : h0*(R*o)=k := by
  rw [hD,hV] at h
  grind

theorem natCast_two_pow (k m : Nat) : ((2^k*m : Nat) : Rat)=power k*(m : Rat) := by
  unfold power; push_cast; rfl

theorem dh_cast1 : (glob.dh : Rat)=power 1096*(oddDh : Rat) := by
  have h : (glob.dh : Rat)=((2^1096*oddDh : Nat) : Rat) := by rw [←dh_split]
  rw [h]; exact natCast_two_pow 1096 oddDh

theorem dh_eq (a b : Nat) (h : a+b=1096) : (glob.dh : Rat)=power a*(power b*(oddDh : Rat)) := by
  rw [←Rat.mul_assoc,←power_add,h]; exact dh_cast1

theorem int_pow_cast (k : Nat) (m : Int) : (((2:Int)^k*m : Int) : Rat)=power k*(m : Rat) := by
  unfold power; push_cast; rfl

theorem nat_pow_cast (k : Nat) : (((2:Int)^k : Int) : Rat)=power k := by
  unfold power; push_cast; rfl

/-- Integrality of one table-related height. -/
theorem corner_den (T : Nat) (hT : 1≤T) (eps : Rat) (P : RPt HForm) (v : VRec) (hv : v∈vtab)
    (hrel : CornerRel glob P v) (hd : P.z.d=0) :
    IsInt (HForm.eval (1/(T : Rat)) (boxCoord 0 T) (boxCoord 1 T) (boxCoord 2 T) eps P.z*(fixedDen T : Rat)) := by
  obtain ⟨s0,hs0,_⟩ := baselineRelief_dyadic 0 T hT
  obtain ⟨s1,hs1,_⟩ := baselineRelief_dyadic 1 T hT
  obtain ⟨s2,hs2,_⟩ := baselineRelief_dyadic 2 T hT
  obtain ⟨⟨kh,hkh⟩,⟨k0,hk0⟩,⟨k1,hk1⟩,⟨k2,hk2⟩⟩ := divOK_of_mem v hv
  obtain ⟨_,_,r3,r4,r5,r6,r7,_,_⟩ := hrel
  have hp : 1096≤baselinePrecision T := by unfold baselinePrecision; omega
  have hpow1 : power (baselinePrecision T)=power 438*power (baselinePrecision T-438) := by
    rw [←power_add,Nat.add_sub_cancel' (by omega : 438≤baselinePrecision T)]
  have hpow2 : power (baselinePrecision T)=power 1096*power (baselinePrecision T-1096) := by
    rw [←power_add,Nat.add_sub_cancel' hp]
  have hc658 : power 658≠0 := power_ne_zero 658
  have hhh : P.z.h0*(power 438*(oddDh : Rat))=(kh : Rat) :=
    cancel_pow _ _ _ _ kh _ _ hc658 (dh_eq 658 438 rfl) (by rw [hkh]; exact int_pow_cast 658 kh) r3
  have hgg : P.z.g*(power 1096*(oddDh : Rat))=(v.g.val : Rat) := by
    rw [←r4,dh_cast1]
  have hb : ∀ (b : Rat) (k : Int) (w : Int), w=2^746*k → b*(glob.dh : Rat)=(w : Rat) →
      b*(power 350*(oddDh : Rat))=(k : Rat) := by
    intro b k w hw hbw
    exact cancel_pow _ _ _ _ k _ _ (power_ne_zero 746) (dh_eq 746 350 rfl) (by rw [hw]; exact int_pow_cast 746 k) hbw
  have e : (fixedDen T : Rat)=(oddDh : Rat)*(T : Rat)*power (baselinePrecision T) := by
    unfold fixedDen; rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow]; rfl
  have hb0 : boxCoord 0 T=(s0 : Rat)/power (baselinePrecision T)*power 350 := by unfold boxCoord; rw [hs0]
  have hb1 : boxCoord 1 T=(s1 : Rat)/power (baselinePrecision T)*power 350 := by unfold boxCoord; rw [hs1]
  have hb2 : boxCoord 2 T=(s2 : Rat)/power (baselinePrecision T)*power 350 := by unfold boxCoord; rw [hs2]
  have hT' : (T : Rat)≠0 := by
    intro h; have h' : (T : Rat)=((0 : Nat) : Rat) := h
    rw [Rat.natCast_inj] at h'; omega
  rw [e,hb0,hb1,hb2,height_den_alg P.z hd eps kh v.g.val k0 k1 k2 s0 s1 s2 (T : Rat) (oddDh : Rat) (power 438)
    (power (baselinePrecision T-438)) (power 1096) (power (baselinePrecision T-1096)) (power 350)
    (power (baselinePrecision T)) hT' (power_ne_zero _) hpow1 hpow2 hhh hgg (hb _ k0 _ hk0 r5)
    (hb _ k1 _ hk1 r6) (hb _ k2 _ hk2 r7)]
  refine isInt_add (isInt_add (isInt_add (isInt_add ?_ ?_) ?_) ?_) ?_
  · exact isInt_mul (isInt_mul (isInt_int _) (isInt_nat _)) ⟨2^(baselinePrecision T-438),(nat_pow_cast _).symm⟩
  · exact isInt_mul (isInt_int _) ⟨2^(baselinePrecision T-1096),(nat_pow_cast _).symm⟩
  · exact isInt_mul (isInt_mul (isInt_nat _) (isInt_int _)) (isInt_nat _)
  · exact isInt_mul (isInt_mul (isInt_nat _) (isInt_int _)) (isInt_nat _)
  · exact isInt_mul (isInt_mul (isInt_nat _) (isInt_int _)) (isInt_nat _)

/-! ## The statements for HGT -/

/-- **Common denominator of the fixed reference heights** (preliminary relief `ξ = 0`): every
reference height of every facet of the actual fixed history, times `fixedDen T`, is an integer. -/
theorem fixed_heights_den (N T : Nat) (hT : 1≤T) (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions (Con.relief N T 0))=some out) :
    ∀ f, f∈out → IsInt ((refFacet f).p0.z*(fixedDen T : Rat)) ∧
      IsInt ((refFacet f).p1.z*(fixedDen T : Rat)) ∧ IsInt ((refFacet f).p2.z*(fixedDen T : Rat)) := by
  rw [Con.relief_box] at hh
  obtain ⟨outx,hx,hall⟩ := fixed_corner_forms env hrun _ _ _ _ _ 0 (Rat.le_refl) (by decide) out hh
  intro f hf
  obtain ⟨F,hF,hFe,va,vb,vc,ha,hb,hc,r0,r1,r2⟩ := hall f hf
  have hz := formRun_zero_d outx hx F hF
  rw [hFe]
  exact ⟨corner_den T hT _ F.p0 va ha r0 hz.1,corner_den T hT _ F.p1 vb hb r1 hz.2.1,
    corner_den T hT _ F.p2 vc hc r2 hz.2.2⟩

/-- **The same for the preliminary reference `o`** (`Con.preliminary x = some o`): every facet of
`o.facets` is a source-fan facet or has all three corner reference heights (`totalJet` values at
`0`, i.e. `Con.refPoint` heights) in `(1/fixedDen (srcT x))·ℤ`, with
`fixedDen (srcT x) ≤ 2^(9·bitLength (srcT x) + 2288)`. -/
theorem preliminary_fixed_heights_den (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o) :
    fixedDen (srcT x)≤2^(9*bitLength (srcT x)+2288) ∧
    ∀ g, g∈o.facets → g∈SourceRootedFan.macroSourceFan o.environment o.compiled.target 0 o.compiled.weights
        (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length 0) ∨
      (IsInt ((totalJet g.p0.z).value*(fixedDen (srcT x) : Rat)) ∧
        IsInt ((totalJet g.p1.z).value*(fixedDen (srcT x) : Rat)) ∧
        IsInt ((totalJet g.p2.z).value*(fixedDen (srcT x) : Rat))) := by
  refine ⟨fixedDen_le _,?_⟩
  obtain ⟨_,hTx,_,_,_,_,_,hT,_⟩ := Con.source_link x src hx 0 0 o ho
  obtain ⟨cs,hlen,hrun,hcyc,_,_,hsplice⟩ := Con.reference_decomposition x src hx 0 0 o ho
  intro g hg
  rw [hsplice,ConvexUnfolding.SectionD.SourceReferenceSplice.splice_mem] at hg
  rcases hg with hs|hg
  · exact Or.inl hs
  · right
    obtain ⟨t,f,hf,rfl⟩ := Con.mem_referenceCells_facet cs hlen g (List.mem_of_mem_drop hg)
    have h := fixed_heights_den (srcN x) (srcT x) (by rw [←hTx]; exact hT) o.environment hrun _ hcyc f hf
    have e : ∀ q : E3, (totalJet q.z).value=(refPt q).z := fun _ => rfl
    rw [e,e,e]
    show IsInt ((refFacet (rotate t f)).p0.z*_) ∧ IsInt ((refFacet (rotate t f)).p1.z*_) ∧
      IsInt ((refFacet (rotate t f)).p2.z*_)
    rw [refFacet_rotate]
    cases t
    · exact h
    · exact ⟨h.2.1,h.2.2,h.1⟩
    · exact ⟨h.2.2,h.1,h.2.1⟩

end ConvexUnfolding.SectionI.SizeBounds
