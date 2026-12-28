# Agda Source Overview

This directory contains the formal development for lazy duality and
recursive session types.  The main line of the development uses `Types.IND1`
for syntax, `Types.COI` as the coinductive semantics, and `DualTail1` as the
stack-based interpretation from inductive recursive types into the coinductive
model.

## Main Development

All the main development and its infrastructure below are checked with
`--safe` in Agda 2.9.0. No result in the main proof chain uses a postulate or an
extensionality hypothesis. All three type representations use length-indexed
vectors for choices, with the length inferred in the constructor, and branch
relations use the standard library's `Pointwise`.
Recursive traversals remain explicit when required by Agda's termination or
guardedness checker; other branch proofs use standard vector operations.

- `LazyDuality.agda`
  Gives the definitional head equations for the lazy-duality operator
  `dualS`/`dualG` from `Types.IND1`. The operator reduces exposed guarded heads
  and suspends at recursive binders and variables. The module defines
  observational lazy duality, proves its
  symmetry and involutive behavior, gives small examples, and proves `ground`,
  the comparison with coinductive duality.

- `Conversion.agda`
  Defines the syntactic conversion judgments `ConvT` and `ConvS`, including
  unrolling and lazy-duality conversion rules.  It proves soundness of
  conversion with respect to the coinductive model.  Renaming and substitution
  soundness are implemented through explicit coalgebras (`RenRel` and
  `SubRel`) behind the public facade lemmas `rename-soundS/G/T`,
  `lookupSub`, and `subst-soundS/G/T`.

- `LazyDualSoundness.agda`
  Compares observational lazy duality with the coinductive relational
  duality in `Types.COI`.  It proves `ld-sound` and `ld-complete`, relating
  `S ⊥ld R` exactly to duality of the stack interpretations.  The proof uses
  explicit coalgebras for syntactic equivalence, semantic equivalence
  reflection, and lazy-duality observations.

- `ConversionLazyDualSoundness.agda`
  Bridges the syntactic conversion presentation of lazy duality with the
  observational relation.  It proves `conv-dual-sound-ld`, deriving
  `S ⊥ld R` from a conversion proof that `dualS S` converts to `R`.  It also
  proves both directions of the equivalence-level characterization relating
  `S ⊥ld R` and syntactic equivalence between `dualS S` and `R`, and packages
  the main comparison results as `master-comparison`.

- `ConversionCompletenessCounterexample.agda`
  Records the period-collapse example behind the failure of the converse
  completeness direction for conversion.  The module proves observational
  lazy duality for `μX.?X` and `μX.!!X` and proves
  `not-convertible` by erasing full conversion derivations to the spine calculus.

- `ConversionSpine.agda`
  Defines the erased transmission spine and its finite trace invariant.
  Proves preservation under all spine conversion rules and distinguishes
  the one- and two-transmission cycles in safe Agda.

- `Examples.agda`
  Collects small examples that are useful for the paper and for regression
  checking.  These include message-closure examples, lazy-duality examples,
  and a Bernardi-Hennessy-shaped counterexample showing non-involutivity of a
  naive syntactic duality operation.

## Semantic and Syntactic Infrastructure

- `Auxiliary/FinProperties.agda`
  `punchIn-punchIn` exchanges two ordered insertions, and `↑ˡ-punchIn`
  commutes right extension with insertion. Both laws are stated directly
  on finite indices, independently of the session syntax.

- `Auxiliary/VecProperties.agda`
  Shared lemmas identifying explicit traversals with `Vec.map`, composing
  such maps, and lifting and reflecting pointwise relations using the
  standard library.

- `Types/COI.agda`
  Coinductive session types, payload types, equivalence, relational duality,
  functional duality, and the basic properties connecting them.

- `Types/IND1.agda`
  Current inductive syntax for payload and session types with recursive
  binders, ordinary de Bruijn variables, and explicit suspended duals.
  The `Substitution` record shares the syntax traversal, vector-map proof,
  and pointwise congruence proof between renaming (`indexSub`) and
  simultaneous substitution (`sessionSub`). Each instance specifies how to
  interpret a variable and how to lift environments under a binder, and
  proves that lifting preserves pointwise equality. The
  `Renaming` record bundles renaming with congruence and composition.
  Its `rename-square` lemma lifts the two index equations in
  `Auxiliary.FinProperties` to weakening laws without extensionality.
  One record per syntactic category supplies both laws for session types,
  heads, payload types, and branch vectors. Renamings and substitutions
  use the standard library's functional vectors for environments, and
  `Data.Fin.lift`, `punchIn`, and `_↑ˡ_` for finite-index operations.

- `DualTail1.agda`
  Stack-based interpretation of inductive recursive session types into the
  coinductive model. Recursive bodies are stored in a stack, variables are
  unfolded by lookup, and suspensions switch between ordinary and dual
  interpretation modes. The module also contains the tail-recursive comparison
  theorem for `Types.Tail1`.

- `Types/Tail1.agda`
  Tail-recursive session syntax with closed channel payloads and the direct
  structural duality operation used by the older tail-recursive comparison.

- `MessageClosure.agda`
  Translation from `Types.IND1` into `Types.Tail1` that closes channel payloads
  by replacing open payload occurrences with closed session types.

- `Types/Direction.agda`
  Send/receive directions, represented by booleans, and involution of
  direction duality using the standard library's Boolean negation law.

## Older Or Supporting Modules

- `Auxiliary/Extensionality.agda`
  Functional extensionality postulate retained for the older polarized syntax
  development. Not imported by the main development.

- `Duality.agda`
  Older development based on `Types.IND`, which has polarized variables and a
  more global syntactic duality proof.  It is useful historical context but is
  not the current lazy-duality line.

- `DualRel.agda`
  Inductive relational duality for the older `Types.IND` syntax.

- `STypeCongruence.agda`
  Congruence lemmas for coinductive session equivalence using session-type
  holes.

- `Types/IND.agda`
  Older inductive syntax with polarized variables, plus associated weakening,
  substitution, and duality operations.

## Out Of Focus

`OutOfFocus/` contains older or partial developments kept for reference:

- `OutOfFocus/DualContractive.agda`
  Exploration of contractive recursive session types and alternative
  substitution/weakening encodings.

- `OutOfFocus/Max.agda`
  Finite-index maximum lemmas used by the contractive exploration.

- `OutOfFocus/MessageClosureProperties.agda`
  Partial proof work about semantic preservation of message closure.
