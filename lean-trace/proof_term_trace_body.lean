/-
proof_term_trace: the walk through Lean's own proof terms.

What it does. Lean keeps, for every theorem it has accepted, the proof term its kernel checked. This file reads those
terms. It lists every declaration of the release whose own statement or proof term holds one of the rules that give a
value to an operation that cannot be done (the 74 names of the count: a number divided by zero, the inverse of zero,
the logarithm of zero, a derivative, an integral or a sum that does not exist, and the rest), whether the proof wrote
the rule by name or a tactic such as the simplifier applied it without the proof naming it. Then it walks from the
release's main theorems down through the proof terms, inside the release's own declarations, and prints the chain to
each such declaration that the walk meets. A chain printed here is Lean's own record: each step is a constant that
stands in the checked term of the step before.

One thing a term does not record: a rule that the simplifier applies as a step true by definition (a lemma proved by
rfl) leaves no constant behind. None of the division rules is of that kind in a field or in the real numbers.

How it is run. The runner writes the import lines of the release above this text, and sets two environment variables:
TRACE_ROOTS, the first name of the release's own modules, separated by commas (NavierStokes,Euler), and TRACE_MAINS,
the full names of the main theorems, separated by commas. Then: lake env lean <this file>

Run on 21 December 2026 with Lean v4.34.0-rc2 on OpenAI's Navier-Stokes release and on a small stand-in project; an
earlier draft of the same day, slower and with the same output, ran on the stand-in project with Lean v4.37.0-rc2.
Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Revision 2, 21 December 2026 (Response 151), by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, under the direction
of Grimm Oracular Δαίμων; revision 1 was written on 16 December 2026 (Response 120) by Claude Opus 5.5 and had not been run.
-/
open Lean Elab Command

namespace ProofTermTrace

def ruleNames : Array String := #[
  "div_zero", "inv_zero", "zero_div", "div_eq_zero_iff", "inv_eq_zero", "mod_zero", "ediv_zero", "emod_zero",
  "tdiv_zero", "fdiv_zero", "tmod_zero", "fmod_zero", "log_zero", "logb_zero", "log_neg_eq_log",
  "log_div_self", "arg_zero", "arg_div_self", "sqrt_eq_zero_of_nonpos", "sqrt_eq_zero'", "zero_rpow",
  "zero_zpow", "zero_cpow", "rpow_def_of_neg", "integral_undef", "of_integral_ne_zero",
  "integral_non_aestronglyMeasurable", "tsum_eq_zero_of_not_summable", "tprod_eq_one_of_not_multipliable",
  "deriv_zero_of_not_differentiableAt", "differentiableAt_of_deriv_ne_zero",
  "fderiv_zero_of_not_differentiableAt", "derivWithin_zero_of_not_differentiableWithinAt",
  "fderivWithin_zero_of_not_differentiableWithinAt", "lineDeriv_zero_of_not_lineDifferentiableAt",
  "derivWithin_zero_of_not_accPt", "fderivWithin_zero_of_not_accPt", "derivWithin_zero_of_notMem_closure",
  "fderivWithin_zero_of_notMem_closure", "riemannZeta_one", "completedRiemannZeta_one",
  "riemannZeta_one_ne_zero", "riemannZeta_ne_zero_of_one_le_re", "riemannZeta_conj", "Gamma_zero",
  "Gamma_neg_nat_eq_zero", "Gamma_eq_zero_iff", "Gammaℝ_eq_zero_iff", "tan_pi_div_two",
  "tan_eq_zero_of_cos_eq_zero", "arcsin_of_one_le", "arcsin_of_le_neg_one", "arccos_of_one_le",
  "arccos_of_le_neg_one", "sSup_of_not_bddAbove", "iSup_of_not_bddAbove", "sInf_of_not_bddBelow",
  "iInf_of_not_bddBelow", "card_eq_zero_of_infinite", "toNat_top", "toReal_top", "toNNReal_top",
  "tsub_eq_zero_of_le", "sub_eq_zero_of_le", "gradient_eq_zero_of_not_differentiableAt",
  "nonsing_inv_apply_not_isUnit", "dist_eq_zero_of_not_reachable", "csSup_of_not_bddAbove",
  "csInf_of_not_bddBelow", "sSup_empty", "sInf_empty", "isNat_inv_zero", "isInt_ediv_zero",
  "isInt_emod_zero"]

def kindA : Array String := #[
  "div_zero", "inv_zero", "mod_zero", "ediv_zero", "emod_zero", "tdiv_zero", "fdiv_zero", "tmod_zero",
  "fmod_zero", "log_zero", "logb_zero", "log_neg_eq_log", "arg_zero", "integral_undef",
  "of_integral_ne_zero", "integral_non_aestronglyMeasurable", "tsum_eq_zero_of_not_summable",
  "tprod_eq_one_of_not_multipliable", "deriv_zero_of_not_differentiableAt",
  "differentiableAt_of_deriv_ne_zero", "fderiv_zero_of_not_differentiableAt",
  "derivWithin_zero_of_not_differentiableWithinAt", "fderivWithin_zero_of_not_differentiableWithinAt",
  "lineDeriv_zero_of_not_lineDifferentiableAt", "derivWithin_zero_of_not_accPt",
  "fderivWithin_zero_of_not_accPt", "derivWithin_zero_of_notMem_closure",
  "fderivWithin_zero_of_notMem_closure", "riemannZeta_one", "completedRiemannZeta_one",
  "riemannZeta_one_ne_zero", "Gamma_zero", "Gamma_neg_nat_eq_zero", "Gamma_eq_zero_iff",
  "Gammaℝ_eq_zero_iff", "tan_pi_div_two", "tan_eq_zero_of_cos_eq_zero", "sSup_of_not_bddAbove",
  "iSup_of_not_bddAbove", "sInf_of_not_bddBelow", "iInf_of_not_bddBelow", "card_eq_zero_of_infinite",
  "toNat_top", "toReal_top", "toNNReal_top", "gradient_eq_zero_of_not_differentiableAt",
  "nonsing_inv_apply_not_isUnit", "dist_eq_zero_of_not_reachable", "csSup_of_not_bddAbove",
  "csInf_of_not_bddBelow", "isNat_inv_zero", "isInt_ediv_zero", "isInt_emod_zero"]

def lastPart : Name → String
  | .str _ s => s
  | _ => ""

def splitNames (s : String) : Array Name :=
  ((s.splitOn ",").filter (· ≠ "")).map String.toName |>.toArray

/-- The constants in a declaration's statement and in its value (its proof term, for a theorem). -/
def usedConsts (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

def moduleOf (env : Environment) (modNames : Array Name) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => (modNames[i.toNat]?).getD .anonymous
  | none => .anonymous

def chainTo (parent : Std.HashMap Name Name) (n : Name) : List Name := Id.run do
  let mut path := [n]
  let mut cur := n
  for _ in [0:100000] do
    match parent.get? cur with
    | some p => path := p :: path; cur := p
    | none => break
  return path

end ProofTermTrace

open ProofTermTrace in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := splitNames ((← IO.getEnv "TRACE_ROOTS").getD "")
  let mainsAsked := splitNames ((← IO.getEnv "TRACE_MAINS").getD "")
  let maxChains := ((← IO.getEnv "TRACE_MAX_CHAINS").getD "6").toNat!
  -- the list of module names is taken once: asking the environment for it at every constant made the walk of a
  -- large release take most of an hour
  let modNames := env.allImportedModuleNames
  let relMod : Array Bool := modNames.map fun m => roots.contains m.getRoot
  let inRelease : Name → Bool := fun c =>
    match env.getModuleIdxFor? c with
    | some i => (relMod[i.toNat]?).getD false
    | none => false
  let out ← IO.getStdout
  let mains := mainsAsked.filter env.contains
  IO.println s!"PROOF-TERM TRACE. Lean {Lean.versionString}"
  IO.println s!"modules of the release: first names {roots.toList}"
  IO.println s!"main theorems asked for: {mainsAsked.size}; found in what Lean loaded: {mains.size}"
  for m in mainsAsked do
    if !env.contains m then IO.println s!"   NOT FOUND: {m}"
  -- the rules: every constant outside the release whose last name is one of the 74
  let (ruleSet, released) := env.constants.fold
    (fun (acc : Std.HashSet Name × Array Name) c _ =>
      if inRelease c then (acc.1, acc.2.push c)
      else if ruleNames.contains (lastPart c) then (acc.1.insert c, acc.2)
      else acc)
    (({} : Std.HashSet Name), (#[] : Array Name))
  IO.println s!"declarations of the release that Lean loaded (helpers Lean makes included): {released.size}"
  IO.println s!"rule constants present in the libraries: {ruleSet.size}"
  out.flush
  -- 1. the release's own declarations whose term holds a rule
  let mut direct : Array (Name × Array Name) := #[]
  let mut usedOf : Std.HashMap Name (Array Name) := {}
  for c in released do
    if let some ci := env.find? c then
      let us := usedConsts ci
      usedOf := usedOf.insert c us
      let hits := us.filter ruleSet.contains
      if !hits.isEmpty then direct := direct.push (c, hits)
  -- 2. the walk from the main theorems, inside the release
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  for r in mains do
    if !seen.contains r then
      seen := seen.insert r
      queue := queue.push r
  let mut head := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for d in (usedOf.get? cur).getD #[] do
      if !seen.contains d && inRelease d then
        seen := seen.insert d
        parent := parent.insert d cur
        queue := queue.push d
  IO.println s!"declarations of the release that the main theorems rest on, through the proof terms: {queue.size}"
  out.flush
  -- totals, rule by rule
  let mut perRule : Std.HashMap String (Nat × Nat) := {}
  for (c, hits) in direct do
    let reached := seen.contains c
    let mut done : Array String := #[]
    for h in hits do
      let k := lastPart h
      if !done.contains k then
        done := done.push k
        let (a, b) := (perRule.get? k).getD (0, 0)
        perRule := perRule.insert k (a + 1, if reached then b + 1 else b)
  let reachedAll := (direct.filter fun (c, _) => seen.contains c).size
  let directA := direct.filter fun (_, hits) => hits.any fun h => kindA.contains (lastPart h)
  let reachedA := (directA.filter fun (c, _) => seen.contains c).size
  let isDiv : Name → Bool := fun h => lastPart h == "div_zero" || lastPart h == "inv_zero"
  let directDiv := direct.filter fun (_, hits) => hits.any isDiv
  let reachedDiv := (directDiv.filter fun (c, _) => seen.contains c).size
  IO.println ""
  IO.println "RESULT"
  IO.println s!"declarations of the release whose checked term holds a rule of the list: {direct.size}; of them the main theorems rest on: {reachedAll}"
  IO.println s!"   holding a rule of kind A (every use gives a value where mathematics gives none): {directA.size}; of them the main theorems rest on: {reachedA}"
  IO.println s!"   holding div_zero or inv_zero (a number divided by zero, or the inverse of zero, given the value zero): {directDiv.size}; of them the main theorems rest on: {reachedDiv}"
  IO.println ""
  IO.println "RULE BY RULE (declarations whose term holds it; of them, those the main theorems rest on)"
  for name in ruleNames do
    if let some (a, b) := perRule.get? name then
      let kind := if kindA.contains name then "A" else "B"
      IO.println s!"   {name} (kind {kind}): {a}; {b}"
  -- 3. the chains
  IO.println ""
  IO.println s!"CHAINS, from a main theorem down to a declaration whose term holds the rule (up to {maxChains} for a rule, the shortest first)"
  for name in ruleNames do
    let mut holders : Array (Nat × Name × Array Name) := #[]
    for (c, hits) in direct do
      if seen.contains c && hits.any (fun h => lastPart h == name) then
        holders := holders.push ((chainTo parent c).length, c, hits.filter (fun h => lastPart h == name))
    if holders.isEmpty then continue
    let sorted := holders.qsort (fun a b => a.1 < b.1)
    IO.println ""
    IO.println s!"RULE {name}: {sorted.size} declarations on the way to a main theorem"
    let mut shown := 0
    for (len, c, hits) in sorted do
      if shown ≥ maxChains then break
      shown := shown + 1
      IO.println s!"   chain of {len - 1} steps, ending in a term that holds {hits.toList}:"
      let mut i := 0
      for step in chainTo parent c do
        let line := match (← liftCoreM (findDeclarationRanges? step)) with
          | some r => toString r.range.pos.line
          | none => "?"
        IO.println s!"      [{i}] {step}   [{moduleOf env modNames step}, line {line}]"
        i := i + 1
  -- 4. every declaration that holds a rule
  IO.println ""
  IO.println "EVERY DECLARATION OF THE RELEASE WHOSE TERM HOLDS A RULE (on the way to a main theorem: yes or no)"
  for (c, hits) in direct do
    let line := match (← liftCoreM (findDeclarationRanges? c)) with
      | some r => toString r.range.pos.line
      | none => "?"
    IO.println s!"   {if seen.contains c then "yes" else "no "} | {c} | {moduleOf env modNames c}, line {line} | {hits.toList}"
  out.flush
  -- 5. for scale: everything below the main theorems, the libraries included
  let mut seenAll : Std.HashSet Name := {}
  let mut q2 : Array Name := #[]
  for r in mains do
    if !seenAll.contains r then
      seenAll := seenAll.insert r
      q2 := q2.push r
  let mut h2 := 0
  let mut outside := 0
  while h2 < q2.size do
    let cur := q2[h2]!
    h2 := h2 + 1
    if let some ci := env.find? cur then
      let us := (usedOf.get? cur).getD (usedConsts ci)
      if !inRelease cur && us.any ruleSet.contains then outside := outside + 1
      for d in us do
        if !seenAll.contains d then
          seenAll := seenAll.insert d
          q2 := q2.push d
  IO.println ""
  IO.println s!"FOR SCALE: constants below the main theorems, the libraries included: {q2.size}; library declarations among them whose own term holds a rule: {outside}"
  IO.println "END OF THE PROOF-TERM TRACE"
