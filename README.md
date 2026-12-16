# Extended Predicative Googology (EPGGG)

**English** · [中文](README.zh.md) · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG is an Agda project about large numbers. Why should we expect a given computation to terminate? How large is the ordinal used to define it?

## What is extended predicative googology?

Googology studies the definition and comparison of large numbers. Here we first construct an ordinal, then use the fast-growing hierarchy on trees to define a natural number. The ordinal measures the level reached by the construction. The actual number also depends on the fundamental sequences chosen at limits.

Predicativity requires building objects from below, without appealing to a totality containing the object being defined. The Feferman–Schütte analysis of predicativity gives the bound $`\Gamma_0`$. We use **extended predicativity** in Martin-Löf’s sense. It admits well-founded trees, universes and inductive-recursive definitions and can thus go beyond $`\Gamma_0`$. For this perspective and its application to a Mahlo universe, see [Dybjer and Setzer (2024)](https://doi.org/10.1093/logcom/exad022).

## Programme

1. In extended predicative type theory, explicitly construct a Brouwer tree representing a large ordinal using the tree constructors, recursion and folds. Its definition must be a closed term. Compute a large number using the fast-growing hierarchy on the resulting tree. The construction must use no additional axioms and must itself guarantee termination.
2. In the same framework, establish the exact ordinal value of the tree by comparison with a specified benchmark. The proof must likewise use no additional axioms. Choose **one** of the following two benchmarks, then prove both a lower and an upper bound on the ordinal of the tree.
   - **An ordinal notation.** Lower bound: the value of the notation is at most the ordinal of the tree. Upper bound: the ordinal of the tree is at most the value of the notation.
   - **The proof-theoretic ordinal of a theory $`T`$.** Treat formal proofs in $`T`$ as finite objects. Lower bound: every primitive recursive linear order that $`T`$ proves well-founded is indeed well-founded, with order type at most the ordinal of the tree. Upper bound: exhibit a family of primitive recursive linear orders, each proved well-founded by $`T`$, such that the ordinal of the tree is at most the supremum of their order types.
3. Repeat for stronger theories, ultimately giving extended predicative reductions for theories for which none are known. At that point the second step must use the theory as its benchmark.

The first step concerns how the tree is constructed. An intermediate representation may carry extra information if, within type theory, it admits a decomposition into Brouwer tree constructors that preserves ordinal value and supports recursion on the branches. Theories and ordinal notations can inspire the construction and serve as benchmarks for its strength. If we obtain a relation by enumerating proofs or reading ordinal notations, simply unfolding that relation into a tree does not meet this requirement. Agda checks types and termination. Assessing the method also requires examining the definition itself.

Let $`S`$ be an explicitly specified fragment of type theory whose rules all have an extended predicative justification. An extended predicative reduction of $`T`$ to $`S`$ requires $`S`$ to prove the consistency of $`T`$ and every $`\Pi^0_2`$ theorem of $`T`$. When $`T`$ contains elementary arithmetic and proves that finite linear orders are well-founded, proving the lower bound for the theory within $`S`$ yields such a reduction. We may determine $`S`$ from the rules actually used once the proof is complete, but those rules must be listed and the construction and proofs checked to lie within them. The principles of $`T`$ may themselves be impredicative. Comparison with an ordinal notation alone does not give a reduction.

Outside the type theory, one can also formalise $`T`$ in a stronger metatheory, allow classical reasoning, and prove that the proof-theoretic ordinal of $`T`$ in the usual sense equals the ordinal of the tree. This checks the size of the tree independently. It is not required to complete the three steps and cannot replace the internal proofs. The existence of the large number rests on the first step, and the reduction on the proof within type theory in the second.

## The underlying question

**How far can extended predicative principles of construction reach?**

For an explicitly specified set of rules this is a mathematical question: how large are the ordinals they can construct? The constructions in the programme approach the answer from below. An upper bound must be proved outside those rules.

Extended predicativity is not itself a fixed formal system. When the existing rules cannot reach a stronger theory, we need a new principle of construction together with an explanation, in terms of its meaning, of why it still builds from below. The Mahlo universe is an example. Whether such principles have an ultimate limit remains open.

No step of the programme presupposes an answer, but each advance supplies new evidence.

## Current status

We have completed the first two steps for **the extended Buchholz ordinal (EBO)** $`\psi_0(\Lambda)`$, where $`\Lambda`$ is the least fixed point of $`\alpha\mapsto\Omega_\alpha`$. Neither step uses additional axioms.

For the first step, [Tree.lagda.md](src/EBO/Tree.lagda.md) explicitly constructs the Brouwer tree `ψ₀ Λ` without using any ordinal notation, and Agda checks termination of the computation `FGH (ψ₀ Λ) 99`. For the second step, [Statement.lagda.md](src/EBO/Statement.lagda.md) states that this tree has the same ordinal value as EBO in the extended Buchholz notation, and [Proof.agda](src/EBO/Proof.agda) proves it. The value of the notation is obtained by expanding fundamental sequences, and [OrderType.agda](src/EBO/OrderType.agda) proves that it equals the order type of the countable normal forms.

Finite trees, subscripts and the trees at each ordinal level share one construction. Zero and successor generate the finite trees `ℕ`. Adding limits indexed by `ℕ` with a structural step between consecutive terms gives the countable level $`\mathcal{T}_0`$. This is the lowest target of collapse, since its successor rule takes a countable sum. A final fold, the fast-growing hierarchy, turns a countable tree into a function on finite trees. Evaluating it at $`99`$ gives the finite tree `BigNumber.big`.

The [isomorphism between `ℕ` and the standard `Nat.ℕ`](src/EBO/Tree/Naturals.lagda.md) preserves addition and strict order. The same module verifies the three equations of the fast-growing hierarchy on standard naturals.

Paths in a subscript tree determine the available domains for fundamental sequences. The fold itself supplies the maps for reindexing, so no comparison of subscripts is needed. The [barrier theorem](src/EBO/Barrier.lagda.md) shows that if an extension preserves the original countable subscripts as an exact initial segment and adds a common strict upper bound for them, then bounded trichotomy implies LPO.

The third step remains a long-term goal. For the proof-theoretic background on $`\Pi^1_1`$ transfinite recursion, see [Rathjen (2010, §§12 and 16)](https://eprints.whiterose.ac.uk/id/eprint/76751/).

## Checking the proof

To review the ordinal claim for EBO, check the tree construction in [Tree](src/EBO/Tree.lagda.md), the reference notation in [Notation](src/EBO/Notation.lagda.md), and the interpretations, order and theorem statement in [Statement](src/EBO/Statement.lagda.md). The first command checks the main proof, including the finite-tree isomorphism. The second checks that the value of the notation is its order type. The third checks the barrier theorem independently.

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda standard library](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

With this version of the standard library registered in Agda, run the following commands at the project root. The project enables `--safe` and `--without-K`.

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
agda src/EBO/OrderType.agda +RTS -M6G -RTS
agda src/EBO/Barrier.lagda.md +RTS -M6G -RTS
```

## Citation

See [`CITATION.bib`](CITATION.bib).

## License

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). See [`LICENSE`](LICENSE) for the full text. © 2026 Bedrock Institute.
