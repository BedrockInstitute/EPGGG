# Extended Predicative Googology (EPGGG)

**English** · [中文](README.zh.md) · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG is an Agda project about large numbers. Why should we expect a given computation to terminate? How large is the ordinal used to define it?

## What is extended predicative googology?

Googology studies the definition and comparison of large numbers. Here we first construct an ordinal, then use the fast-growing hierarchy on trees to define a natural number. The ordinal measures the level reached by the construction. The actual number also depends on the fundamental sequences chosen at limits.

Predicativity requires building objects from below, without appealing to a totality containing the object being defined. The Feferman–Schütte analysis of predicativity gives the bound $`\Gamma_0`$. We use **extended predicativity** in Martin-Löf’s sense. It admits well-founded trees, universes and inductive-recursive definitions and can thus go beyond $`\Gamma_0`$. For this perspective and its application to a Mahlo universe, see [Dybjer and Setzer (2024)](https://doi.org/10.1093/logcom/exad022).

## Programme

1. In extended predicative type theory, explicitly construct a Brouwer tree representing a large ordinal using the tree constructors, recursion and folds. Its definition must be a closed term. Compute a large number using the fast-growing hierarchy on the resulting tree. The construction must use no additional axioms and must itself guarantee termination.
2. In the same framework, establish the exact ordinal value of the tree by comparison with a specified notation or the proof-theoretic ordinal of a theory. The proof must likewise use no additional axioms.
3. Repeat for stronger theories, ultimately giving extended predicative reductions for theories for which none are known.

The first step concerns how the tree is constructed. An intermediate representation may carry extra information if, within type theory, it admits a decomposition into Brouwer tree constructors that preserves ordinal value and supports recursion on the branches. Theories and ordinal notations can inspire the construction and serve as benchmarks for its strength. If we obtain a relation by enumerating proofs or reading ordinal notations, simply unfolding that relation into a tree does not meet this requirement. Agda checks types and termination. Assessing the method also requires examining the definition itself.

Let $`S`$ be the fragment of type theory used in the construction and comparison. An extended predicative reduction of $`T`$ to $`S`$ requires $`S`$ to prove the consistency of $`T`$ and every $`\Pi^0_2`$ theorem of $`T`$. The principles of $`T`$ may themselves be impredicative.

## Current status

We have completed the first two steps for **the extended Buchholz ordinal (EBO)** $`\psi_0(\Lambda)`$, where $`\Lambda`$ is the least fixed point of $`\alpha\mapsto\Omega_\alpha`$. Neither step uses additional axioms.

For the first step, [Tree.lagda.md](src/EBO/Tree.lagda.md) explicitly constructs the Brouwer tree `ψ₀ Λ` without using any ordinal notation, and Agda checks termination of the computation `FGH (ψ₀ Λ) 99`. For the second step, [Statement.lagda.md](src/EBO/Statement.lagda.md) states that this tree has the same ordinal value as EBO in the extended Buchholz notation, and [Proof.agda](src/EBO/Proof.agda) proves it.

Finite trees, subscripts and the trees at each level share one construction. Finite trees index the branches of countable limits and form the type of `BigNumber.big`. [Finite trees and natural numbers](src/EBO/Tree/Naturals.lagda.md) identifies this type `ℕ` with the standard `Nat.ℕ`, proves that the isomorphism preserves addition and strict order, and verifies the three equations of the fast-growing hierarchy on standard naturals.

The construction never compares subscripts. [Barrier.lagda.md](src/EBO/Barrier.lagda.md) gives the reason: if a type of subscripts extends the countable ones beyond all of them and can still compare any two subscripts below a common bound, then LPO holds.

The third step remains a long-term goal. For the proof-theoretic background on $`\Pi^1_1`$ transfinite recursion, see [Rathjen (2010, §§12 and 16)](https://eprints.whiterose.ac.uk/id/eprint/76751/).

## Checking the proof

To review the ordinal claim, check the tree construction in [Tree](src/EBO/Tree.lagda.md), the reference notation in [Notation](src/EBO/Notation.lagda.md), and the interpretations, order and theorem statement in [Statement](src/EBO/Statement.lagda.md). The first command checks the main proof, including the finite-tree isomorphism. The second checks the barrier theorem independently.

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda standard library](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

With this version of the standard library registered in Agda, run the following commands at the project root. The project enables `--safe` and `--without-K`.

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
agda src/EBO/Barrier.lagda.md +RTS -M6G -RTS
```

## Citation

See [`CITATION.bib`](CITATION.bib).

## License

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). See [`LICENSE`](LICENSE) for the full text. © 2026 Bedrock Institute.
