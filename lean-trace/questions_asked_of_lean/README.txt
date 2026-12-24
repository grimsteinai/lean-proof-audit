Two small files that put questions to Lean itself, so that the trace through the source does not rest on recollection.

Lookup2.lean: which declaration a written name means. Lean v4.37.0-rc2 and Lean v4.34.0-rc2 both reject the examples
marked T2, T3 and T9 and accept the others. So: inside a name space the innermost declaration of the name wins, and
neither an outer level, the root, nor an opened name space is tried (T2, T3, T9); at the root, every declaration of the
name in an opened name space is a candidate, and Lean tells them apart by type (T4 to T7, T10, T11).

Body.lean: what a checked proof term holds. A `have` whose result is never used puts its lemma into the term (usesHave);
a rule listed for the simplifier and left unused is absent, and Lean warns "This simp argument is unused" (viaSimp); a
tactic written after <;> is not run when no goal is left, and its lemma is absent (afterNoGoals).

The files named ...-printed-by-lean-v4.34.0-rc2.txt hold what Lean printed on 21 December 2026.
