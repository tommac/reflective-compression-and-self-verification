/-!
  ReflectiveCompression/SelfReflectionStratification.lean

  Theorem 4: The Self-Reflection Stratification Dichotomy for Computational
  Proof Checkers:
  - Part (a) (Unstratified Self-Reflection Impossibility): No total computable
    certificate checker `check : Expr -> Cert -> Bool` satisfying Hilbert--Bernays--Lob
    derivability conditions (Modus Ponens, Self-Quote Certification D1, Internalized K
    D2, Internalized Quote D3, Hilbert S-combinator, and Diagonalization) can remain
    consistent while certifying its own consistency `impE (boxE botE) botE` or the
    local reflection schema `impE (boxE e) e`.
  - Part (b) (Stratified Reflection Tower Soundness): An explicit infinite
    universe-stratified tower `(TowerExpr u, TowerCert u, towerCheck u, towerDenote u)`
    (`u : Nat`) in which level `u + 1` validly certifies BOTH the full local
    reflection schema `quoteBox e -> lift e` for all `e : TowerExpr u` AND the
    consistency `¬ quoteBox bot_u` of level `u`, proved 100% sound for all `u : Nat`!
-/

namespace ReflectiveCompression

/-! ### Part (a): Unstratified Self-Reflection Impossibility -/

/-- An unstratified self-reflective certificate checker whose object language `Expr`
    contains `botE`, `impE`, and its own certification operator `boxE`, closed under
    propositional combinators (S, contraposition), Hilbert--Bernays--Lob conditions
    (D1, D2, D3), and diagonal fixed points. -/
structure UnstratifiedReflectiveChecker where
  Expr : Type
  Cert : Type
  botE : Expr
  impE : Expr -> Expr -> Expr
  boxE : Expr -> Expr
  check : Expr -> Cert -> Bool
  denote : Expr -> Prop
  denote_bot : denote botE <-> False
  denote_imp : forall a b, denote (impE a b) <-> (denote a -> denote b)
  denote_box : forall a, denote (boxE a) <-> (exists c : Cert, check a c = true)
  -- Modus Ponens and Hilbert-Bernays-Lob conditions D1, D2, D3:
  cert_mp : forall a b,
    (exists c, check (impE a b) c = true) ->
    (exists c, check a c = true) ->
    (exists c, check b c = true)
  cert_d1 : forall a,
    (exists c, check a c = true) ->
    (exists c, check (boxE a) c = true)
  cert_d2 : forall a b,
    exists c, check (impE (boxE (impE a b)) (impE (boxE a) (boxE b))) c = true
  cert_d3 : forall a,
    exists c, check (impE (boxE a) (boxE (boxE a))) c = true
  -- Propositional combinators S and hypothetical syllogism:
  cert_s : forall a b d,
    exists c, check (impE (impE a (impE b d)) (impE (impE a b) (impE a d))) c = true
  cert_trans : forall a b d,
    exists c, check (impE (impE a b) (impE (impE b d) (impE a d))) c = true
  -- Diagonal fixed-point operator: for every `F : Expr -> Expr`? Specifically for
  -- `g <-> (boxE g -> botE)` (Godel sentence) and `l <-> (boxE l -> e)` (Lob sentence):
  diagFor : Expr -> Expr
  cert_diag_fwd : forall target,
    exists c, check (impE (diagFor target) (impE (boxE (diagFor target)) target)) c = true
  cert_diag_bwd : forall target,
    exists c, check (impE (impE (boxE (diagFor target)) target) (diagFor target)) c = true

/-- `Certified S e` holds when `S.check` accepts at least one certificate for `e`. -/
def Certified (S : UnstratifiedReflectiveChecker) (e : S.Expr) : Prop :=
  exists c : S.Cert, S.check e c = true

def CheckerSound (S : UnstratifiedReflectiveChecker) : Prop :=
  forall e : S.Expr, Certified S e -> S.denote e

def CheckerConsistent (S : UnstratifiedReflectiveChecker) : Prop :=
  ¬ Certified S S.botE

theorem sound_implies_consistent (S : UnstratifiedReflectiveChecker)
    (hSound : CheckerSound S) : CheckerConsistent S := by
  intro hBot
  exact S.denote_bot.mp (hSound S.botE hBot)

/-- Helper: hypothetical syllogism inside `Certified S`. -/
theorem cert_imp_trans (S : UnstratifiedReflectiveChecker) {a b d : S.Expr}
    (h1 : Certified S (S.impE a b)) (h2 : Certified S (S.impE b d)) :
    Certified S (S.impE a d) :=
  S.cert_mp (S.impE b d) (S.impE a d)
    (S.cert_mp (S.impE a b) _ (S.cert_trans a b d) h1) h2

/-- Internalized Lob's Theorem for any `UnstratifiedReflectiveChecker`:
    if `S` certifies `impE (boxE target) target`, then `S` certifies `target`! -/
theorem internalized_lob (S : UnstratifiedReflectiveChecker) (target : S.Expr)
    (hPrem : Certified S (S.impE (S.boxE target) target)) :
    Certified S target := by
  let L := S.diagFor target
  -- 1. `L -> (box L -> target)` is certified; quote via D1 and distribute via D2 twice:
  --    `box L -> box (box L -> target)` -> `box L -> (box (box L) -> box target)`!
  have h1 : Certified S (S.impE L (S.impE (S.boxE L) target)) := S.cert_diag_fwd target
  have h2 : Certified S (S.boxE (S.impE L (S.impE (S.boxE L) target))) := S.cert_d1 _ h1
  have h3 : Certified S (S.impE (S.boxE L) (S.boxE (S.impE (S.boxE L) target))) :=
    S.cert_mp _ _ (S.cert_d2 L (S.impE (S.boxE L) target)) h2
  have h4 : Certified S (S.impE (S.boxE (S.impE (S.boxE L) target))
      (S.impE (S.boxE (S.boxE L)) (S.boxE target))) :=
    S.cert_d2 (S.boxE L) target
  have h5 : Certified S (S.impE (S.boxE L) (S.impE (S.boxE (S.boxE L)) (S.boxE target))) :=
    cert_imp_trans S h3 h4
  -- 2. Combine with D3 (`box L -> box (box L)`) via Hilbert S-combinator to obtain `box L -> box target`!
  have h6 : Certified S (S.impE (S.impE (S.boxE L) (S.boxE (S.boxE L)))
      (S.impE (S.boxE L) (S.boxE target))) :=
    S.cert_mp _ _ (S.cert_s (S.boxE L) (S.boxE (S.boxE L)) (S.boxE target)) h5
  have h7 : Certified S (S.impE (S.boxE L) (S.boxE target)) :=
    S.cert_mp _ _ h6 (S.cert_d3 L)
  -- 3. Compose `box L -> box target` with `hPrem : box target -> target` to get `box L -> target`!
  have h8 : Certified S (S.impE (S.boxE L) target) :=
    cert_imp_trans S h7 hPrem
  -- 4. Apply `cert_diag_bwd : (box L -> target) -> L` to get `Certified S L`, then D1 to get `Certified S (box L)`,
  --    then Modus Ponens with `h8` to get `Certified S target`!
  have hL : Certified S L := S.cert_mp _ _ (S.cert_diag_bwd target) h8
  have hBoxL : Certified S (S.boxE L) := S.cert_d1 L hL
  exact S.cert_mp _ _ h8 hBoxL

/-- Theorem 4(a)(i) (Unstratified Self-Consistency Impossibility):
    No consistent (and hence no sound) unstratified self-reflective checker `S`
    can certify its own consistency `impE (boxE botE) botE`! -/
theorem unstratified_cannot_certify_own_consistency
    (S : UnstratifiedReflectiveChecker) (hCon : CheckerConsistent S) :
    ¬ Certified S (S.impE (S.boxE S.botE) S.botE) := by
  intro hCertCon
  exact hCon (internalized_lob S S.botE hCertCon)

theorem sound_unstratified_cannot_certify_own_consistency
    (S : UnstratifiedReflectiveChecker) (hSound : CheckerSound S) :
    ¬ Certified S (S.impE (S.boxE S.botE) S.botE) :=
  unstratified_cannot_certify_own_consistency S (sound_implies_consistent S hSound)

/-- Theorem 4(a)(ii) (Unstratified Reflection Schema Impossibility):
    No consistent unstratified self-reflective checker `S` can certify the local
    reflection schema `impE (boxE e) e` for all `e : S.Expr`! -/
theorem unstratified_cannot_certify_reflection_schema
    (S : UnstratifiedReflectiveChecker) (hCon : CheckerConsistent S) :
    ¬ (forall e : S.Expr, Certified S (S.impE (S.boxE e) e)) := by
  intro hReflAll
  exact hCon (internalized_lob S S.botE (hReflAll S.botE))

/-! ### Part (b): Stratified Reflection Tower Soundness & Self-Verification -/

/-- Universe-stratified expression hierarchy `TowerExpr u` (`u : Nat`):
    - Level `0`: base propositional calculus (`top0`, `bot0`, `imp0`);
    - Level `u + 1`: extends level `u` via `lift`, `botS`, `impS`, AND the reflective
      quotation operator `quoteBox (e : TowerExpr u)` representing certified truth
      at strictly lower level `u`! -/
inductive TowerExpr : Nat -> Type
  | top0 : TowerExpr 0
  | bot0 : TowerExpr 0
  | imp0 : TowerExpr 0 -> TowerExpr 0 -> TowerExpr 0
  | lift {u : Nat} : TowerExpr u -> TowerExpr (u + 1)
  | botS {u : Nat} : TowerExpr (u + 1)
  | impS {u : Nat} : TowerExpr (u + 1) -> TowerExpr (u + 1) -> TowerExpr (u + 1)
  | quoteBox {u : Nat} : TowerExpr u -> TowerExpr (u + 1)
  deriving DecidableEq

/-- Stratified proof certificates `TowerCert u`:
    Includes propositional Hilbert axioms K and S, Modus Ponens, lifted lower-level
    certificates, quoted lower-level runs (`certQuoteLower e c`), AND the stratified
    reflection certificate `certReflectLower e` proving `quoteBox e -> lift e` at
    level `u + 1`! -/
inductive TowerCert : Nat -> Type
  | axTop0 : TowerCert 0
  | axK0 (a b : TowerExpr 0) : TowerCert 0
  | axS0 (a b d : TowerExpr 0) : TowerCert 0
  | mp0 (prem : TowerExpr 0) : TowerCert 0 -> TowerCert 0 -> TowerCert 0
  | liftCert {u : Nat} : TowerCert u -> TowerCert (u + 1)
  | axKS {u : Nat} (a b : TowerExpr (u + 1)) : TowerCert (u + 1)
  | axSS {u : Nat} (a b d : TowerExpr (u + 1)) : TowerCert (u + 1)
  | mpS {u : Nat} (prem : TowerExpr (u + 1)) : TowerCert (u + 1) -> TowerCert (u + 1) -> TowerCert (u + 1)
  | certQuoteLower {u : Nat} (e : TowerExpr u) (c : TowerCert u) : TowerCert (u + 1)
  | certReflectLower {u : Nat} (e : TowerExpr u) : TowerCert (u + 1)
  | certExFalsoBotLift {u : Nat} : TowerCert (u + 1)

/-- Return the contradiction constant at level `u`. -/
def towerBot : (u : Nat) -> TowerExpr u
  | 0 => .bot0
  | _ + 1 => .botS

/-- Executable total certificate checker `towerCheck u : TowerExpr u -> TowerCert u -> Bool`. -/
def towerCheck : (u : Nat) -> TowerExpr u -> TowerCert u -> Bool
  | 0, e, .axTop0 => decide (e = .top0)
  | 0, e, .axK0 a b => decide (e = .imp0 a (.imp0 b a))
  | 0, e, .axS0 a b d => decide (e = .imp0 (.imp0 a (.imp0 b d)) (.imp0 (.imp0 a b) (.imp0 a d)))
  | 0, e, .mp0 prem cImp cPrem =>
      towerCheck 0 (.imp0 prem e) cImp && towerCheck 0 prem cPrem
  | u + 1, .lift e0, .liftCert c0 => towerCheck u e0 c0
  | _ + 1, _, .liftCert _ => false
  | _ + 1, e, .axKS a b => decide (e = .impS a (.impS b a))
  | _ + 1, e, .axSS a b d => decide (e = .impS (.impS a (.impS b d)) (.impS (.impS a b) (.impS a d)))
  | u + 1, e, .mpS prem cImp cPrem =>
      towerCheck (u + 1) (.impS prem e) cImp && towerCheck (u + 1) prem cPrem
  | u + 1, e, .certQuoteLower eLow cLow =>
      decide (e = .quoteBox eLow) && towerCheck u eLow cLow
  | _ + 1, e, .certReflectLower eLow =>
      decide (e = .impS (.quoteBox eLow) (.lift eLow))
  | u + 1, e, .certExFalsoBotLift =>
      decide (e = .impS (.lift (towerBot u)) .botS)

/-- Stratified denotational semantics `towerDenote u : TowerExpr u -> Prop`:
    notice `quoteBox eLow` at level `u + 1` denotes `exists c, towerCheck u eLow c = true`,
    which refers ONLY to `towerCheck u` (already defined without circularity!). -/
def towerDenote : (u : Nat) -> TowerExpr u -> Prop
  | 0, .top0 => True
  | 0, .bot0 => False
  | 0, .imp0 a b => towerDenote 0 a -> towerDenote 0 b
  | u + 1, .lift e0 => towerDenote u e0
  | _ + 1, .botS => False
  | u + 1, .impS a b => towerDenote (u + 1) a -> towerDenote (u + 1) b
  | u + 1, .quoteBox eLow => exists c : TowerCert u, towerCheck u eLow c = true

theorem towerDenote_bot : forall (u : Nat), towerDenote u (towerBot u) <-> False
  | 0 => Iff.rfl
  | _ + 1 => Iff.rfl

/-- Theorem 4(b)(i) (Global Soundness of the Stratified Reflection Tower):
    For EVERY universe level `u : Nat`, EVERY expression `e : TowerExpr u`, and
    EVERY certificate `c : TowerCert u`, `towerCheck u e c = true -> towerDenote u e`! -/
theorem stratified_tower_sound :
    forall (u : Nat) (e : TowerExpr u) (c : TowerCert u),
      towerCheck u e c = true -> towerDenote u e
  | 0, e, .axTop0, h => by
    have hEq : e = .top0 := of_decide_eq_true h
    subst hEq; trivial
  | 0, e, .axK0 a b, h => by
    have hEq : e = .imp0 a (.imp0 b a) := of_decide_eq_true h
    subst hEq; intro ha _; exact ha
  | 0, e, .axS0 a b d, h => by
    have hEq : e = .imp0 (.imp0 a (.imp0 b d)) (.imp0 (.imp0 a b) (.imp0 a d)) := of_decide_eq_true h
    subst hEq; intro h1 h2 ha; exact h1 ha (h2 ha)
  | 0, e, .mp0 prem cImp cPrem, h => by
    simp [towerCheck, Bool.and_eq_true] at h
    have hImp := stratified_tower_sound 0 (.imp0 prem e) cImp h.1
    have hPrem := stratified_tower_sound 0 prem cPrem h.2
    exact hImp hPrem
  | u + 1, .lift e0, .liftCert c0, h => by
    simp only [towerCheck] at h
    exact stratified_tower_sound u e0 c0 h
  | _ + 1, .botS, .liftCert _, h => by simp [towerCheck] at h
  | _ + 1, .impS _ _, .liftCert _, h => by simp [towerCheck] at h
  | _ + 1, .quoteBox _, .liftCert _, h => by simp [towerCheck] at h
  | u + 1, e, .axKS a b, h => by
    simp only [towerCheck] at h
    have hEq : e = .impS a (.impS b a) := of_decide_eq_true h
    subst hEq; intro ha _; exact ha
  | u + 1, e, .axSS a b d, h => by
    simp only [towerCheck] at h
    have hEq : e = .impS (.impS a (.impS b d)) (.impS (.impS a b) (.impS a d)) := of_decide_eq_true h
    subst hEq; intro h1 h2 ha; exact h1 ha (h2 ha)
  | u + 1, e, .mpS prem cImp cPrem, h => by
    simp [towerCheck, Bool.and_eq_true] at h
    have hImp := stratified_tower_sound (u + 1) (.impS prem e) cImp h.1
    have hPrem := stratified_tower_sound (u + 1) prem cPrem h.2
    exact hImp hPrem
  | u + 1, e, .certQuoteLower eLow cLow, h => by
    simp [towerCheck, Bool.and_eq_true] at h
    rcases h with ⟨rfl, hCheckLow⟩
    exact ⟨cLow, hCheckLow⟩
  | u + 1, e, .certReflectLower eLow, h => by
    simp only [towerCheck] at h
    have hEq : e = .impS (.quoteBox eLow) (.lift eLow) := of_decide_eq_true h
    subst hEq
    intro ⟨cLow, hCheckLow⟩
    exact stratified_tower_sound u eLow cLow hCheckLow
  | u + 1, e, .certExFalsoBotLift, h => by
    simp only [towerCheck] at h
    have hEq : e = .impS (.lift (towerBot u)) .botS := of_decide_eq_true h
    subst hEq
    intro hLowBot
    exact (towerDenote_bot u).mp hLowBot

/-- Theorem 4(b)(ii) (Complete Lower-Level Self-Verification at Every Level `u + 1`):
    While no level `u` can certify its own consistency or reflection schema
    (Theorem `unstratified_cannot_certify_own_consistency`), level `u + 1` simultaneously:
    (1) is consistent (`forall c, towerCheck (u + 1) .botS c = false`),
    (2) certifies the full reflection schema `quoteBox e -> lift e` for EVERY `e : TowerExpr u`, and
    (3) certifies the consistency `impS (quoteBox (towerBot u)) .botS` of level `u`! -/
def certLowerConsistency (u : Nat) : TowerCert (u + 1) :=
  -- Compose `quoteBox (towerBot u) -> lift (towerBot u)` (`certReflectLower`)
  -- with `lift (towerBot u) -> botS` (`certExFalsoBotLift`) via K and S!
  let A : TowerExpr (u + 1) := .quoteBox (towerBot u)
  let B : TowerExpr (u + 1) := .lift (towerBot u)
  let C : TowerExpr (u + 1) := .botS
  -- `c1 : B -> C`
  let c1 : TowerCert (u + 1) := .certExFalsoBotLift
  -- `c2 : (B -> C) -> (A -> (B -> C))`
  let c2 : TowerCert (u + 1) := .axKS (.impS B C) A
  -- `c3 : A -> (B -> C)`
  let c3 : TowerCert (u + 1) := .mpS (.impS B C) c2 c1
  -- `c4 : (A -> (B -> C)) -> ((A -> B) -> (A -> C))`
  let c4 : TowerCert (u + 1) := .axSS A B C
  -- `c5 : (A -> B) -> (A -> C)`
  let c5 : TowerCert (u + 1) := .mpS (.impS A (.impS B C)) c4 c3
  -- `c6 : A -> B`
  let c6 : TowerCert (u + 1) := .certReflectLower (towerBot u)
  .mpS (.impS A B) c5 c6

theorem stratified_tower_certifies_lower_reflection_and_consistency (u : Nat) :
    (forall c : TowerCert (u + 1), towerCheck (u + 1) .botS c = false) /\
    (forall e : TowerExpr u,
      towerCheck (u + 1) (.impS (.quoteBox e) (.lift e)) (.certReflectLower e) = true) /\
    towerCheck (u + 1) (.impS (.quoteBox (towerBot u)) .botS) (certLowerConsistency u) = true := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    cases h : towerCheck (u + 1) .botS c with
    | false => rfl
    | true => exact False.elim (stratified_tower_sound (u + 1) .botS c h)
  · intro e
    simp [towerCheck]
  · simp [certLowerConsistency, towerCheck]

end ReflectiveCompression
