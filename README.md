# EPGGG: Extended Predicative Googology

**English** · [中文](README.zh.md) · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG is an Agda project about large numbers. Why should we expect a given computation to terminate? How large is the ordinal used to define it?

**The extended Buchholz ordinal (EBO)** is $\psi_0(\Lambda)$, where $\Lambda$ is the least fixed point of $\alpha\mapsto\Omega_\alpha$. We have constructed a closed Brouwer tree `ψ₀ Λ`. Agda checks that the computation `FGH (ψ₀ Λ) 99` terminates and that the tree has the same ordinal value as EBO in the extended Buchholz notation. Both results hold without additional axioms.

## What is extended predicative googology?

Googology studies the definition and comparison of large numbers. Here we first construct an ordinal, then use the fast-growing hierarchy on trees to define a natural number. The ordinal measures the level reached by the construction. The actual number also depends on the fundamental sequences chosen at limits.

Predicativity requires building objects from below, without appealing to a totality containing the object being defined. The Feferman–Schütte analysis of predicativity gives the bound $\Gamma_0$. We use **extended predicativity** in Martin-Löf’s sense. It admits well-founded trees, universes and inductive-recursive definitions and can thus go beyond $\Gamma_0$. For this perspective and its application to a Mahlo universe, see [Dybjer and Setzer (2024)](https://doi.org/10.1093/logcom/exad022).

## Programme

1. Construct a closed term representing a large ordinal in extended predicative type theory. Compute a large number from it, with termination guaranteed by construction.
2. In the same framework, establish the exact ordinal value of the term by comparison with a specified notation or the proof-theoretic ordinal of a theory.
3. Repeat for stronger theories, ultimately giving extended predicative reductions for theories for which none are known.

Let $S$ be the fragment of type theory used in the construction and comparison. An extended predicative reduction of $T$ to $S$ requires $S$ to prove the consistency of $T$ and every $\Pi^0_2$ theorem of $T$. The principles of $T$ may themselves be impredicative.

## Current status

For EBO the first two steps are complete. [Tree.lagda.md](src/EBO/Tree.lagda.md) defines the closed tree `ψ₀ Λ` and the number `FGH (ψ₀ Λ) 99` without using any ordinal notation. [Statement.lagda.md](src/EBO/Statement.lagda.md) states that the tree has the same ordinal value as EBO in the extended Buchholz notation, and [Proof.agda](src/EBO/Proof.agda) proves it. [Barrier.lagda.md](src/EBO/Barrier.lagda.md) shows why the construction does not compare subscripts.

The third step remains a long-term goal. For the proof-theoretic background on $\Pi^1_1$ transfinite recursion, see [Rathjen (2010, §§12 and 16)](https://eprints.whiterose.ac.uk/id/eprint/76751/).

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
