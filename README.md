# EPGGG: Extended Predicative Googology

**English** · [中文](README.zh.md) · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG is an Agda project about large numbers. Why should we expect a given computation to terminate? How large is the ordinal used to define it?

**The extended Buchholz ordinal (EBO)** is $\psi_0(\Lambda)$, where $\Lambda$ is the least fixed point of $\alpha\mapsto\Omega_\alpha$. We have constructed a closed Brouwer tree `ψ₀ Λ`. Agda checks that the computation `FGH (ψ₀ Λ) 99` terminates and that the tree has the same ordinal value as EBO in the extended Buchholz notation. Both results hold without additional axioms.

The [article in Chinese](pub/EBO/ebo-zhihu.md) explains the extended predicative approach, develops the construction without comparing subscripts, and states both bounds on the ordinal value.

## Reading the code

[Tree.lagda.md](src/EBO/Tree.lagda.md) contains the entire definition of the number. The trees, collapse and fast-growing hierarchy are independent of ordinal notation. The [fundamental sequence of the closed term](src/EBO/Tree/FundamentalSequence.agda) gives its first computation step.

To check the ordinal value, read the [notation system](src/EBO/Notation.lagda.md) and the [theorem statement](src/EBO/Statement.lagda.md). Each field of the [proof](src/EBO/Proof.agda) answers one question.

| Question | Proof |
|---|---|
| Does every collapsed tower term unfold into a well-founded tree? | [Well-foundedness](src/EBO/WellFoundedness.agda) |
| Does the closed tree reach every finite stage of the collapsed tower? | [Lower bound](src/EBO/LowerBound.agda) |
| Does some finite stage strictly bound each given branch of the closed tree? | [Upper bound](src/EBO/UpperBound.agda) |

The bounds share the [notation calculus](src/EBO/Notation/), [operations on trees](src/EBO/Tree/) and [comparison of unfoldings](src/EBO/Comparison.agda). The lower bound tracks which terms a tree supports. The upper bound assigns ranks that decrease along branches.

## What is extended predicative googology?

Googology studies the definition and comparison of large numbers. Here we first construct an ordinal, then use the fast-growing hierarchy on trees to define a natural number. The ordinal measures the level reached by the construction. The actual number also depends on the fundamental sequences chosen at limits.

Predicativity requires building objects from below, without appealing to a totality containing the object being defined. The Feferman–Schütte analysis of predicativity gives the bound $\Gamma_0$. We use **extended predicativity** in Martin-Löf’s sense. It admits well-founded trees, universes and inductive-recursive definitions and can thus go beyond $\Gamma_0$. For this perspective and its application to a Mahlo universe, see [Dybjer and Setzer (2024)](https://doi.org/10.1093/logcom/exad022).

## Programme

1. Construct a closed term representing a large ordinal in extended predicative type theory. Compute a large number from it, with termination guaranteed by construction.
2. In the same framework, establish the exact ordinal value of the term by comparison with a specified notation or the proof-theoretic ordinal of a theory.
3. Repeat for stronger theories, ultimately giving extended predicative reductions for theories for which none are known.

Let $S$ be the fragment of type theory used in the construction and comparison. An extended predicative reduction of $T$ to $S$ requires $S$ to prove the consistency of $T$ and every $\Pi^0_2$ theorem of $T$. The principles of $T$ may themselves be impredicative.

For EBO we have completed the construction and the comparison with a specified notation. The third step remains a long-term goal. For the proof-theoretic background on $\Pi^1_1$ transfinite recursion, see [Rathjen (2010, §§12 and 16)](https://eprints.whiterose.ac.uk/id/eprint/76751/).

## From a tree to a number

This example uses only zero, successor and countable limits.

```agda
data Ord : Set where
  zero : Ord
  suc  : Ord → Ord
  lim  : (ℕ → Ord) → Ord

iterate : (ℕ → ℕ) → ℕ → ℕ → ℕ
iterate g zero    n = n
iterate g (suc k) n = g (iterate g k n)

f : Ord → ℕ → ℕ
f zero    n = suc n
f (suc α) n = iterate (f α) n n
f (lim α) n = f (α n) n
```

A successor iterates the preceding function. At a limit the input `n` both selects branch `n` and serves as the argument to its function. Since the trees are well founded by construction, Agda checks termination of `f` directly.

## Checking the proof

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda standard library](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

With this version of the standard library registered in Agda, run the following command at the project root. The project enables `--safe` and `--without-K`.

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
```

## Citation

See [`CITATION.bib`](CITATION.bib).

## License

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). See [`LICENSE`](LICENSE) for the full text. © 2026 Bedrock Institute.
