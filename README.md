# Extended Predicative Googology (EPGGG)

**English** · [中文](README.zh.md) · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG is an Agda project about large numbers. Why should we expect a given computation to terminate? How large is the ordinal used to define it?

## What is extended predicative googology?

Googology studies the definition and comparison of large numbers. Here we first construct an ordinal, then use the fast-growing hierarchy on trees to define a natural number. The ordinal measures the level reached by the construction. The actual number also depends on the fundamental sequences chosen at limits.

Predicativity requires building objects from below, without appealing to a totality containing the object being defined. The Feferman–Schütte analysis of predicativity gives the bound $`\Gamma_0`$. We use **extended predicativity** in Martin-Löf’s sense. It admits well-founded trees, universes and inductive-recursive definitions and can thus go beyond $`\Gamma_0`$. For this perspective and its application to a Mahlo universe, see [Dybjer and Setzer (2024)](https://doi.org/10.1093/logcom/exad022).

## Programme

1. Construct a closed term representing a large ordinal in extended predicative type theory. Compute a large number from it, with termination guaranteed by construction.
2. In the same framework, establish the exact ordinal value of the term by comparison with a specified notation or the proof-theoretic ordinal of a theory.
3. Repeat for stronger theories, ultimately giving extended predicative reductions for theories for which none are known.

Let $`S`$ be the fragment of type theory used in the construction and comparison. An extended predicative reduction of $`T`$ to $`S`$ requires $`S`$ to prove the consistency of $`T`$ and every $`\Pi^0_2`$ theorem of $`T`$. The principles of $`T`$ may themselves be impredicative.

## Current status

We have completed the first two steps for **the extended Buchholz ordinal (EBO)** $`\psi_0(\Lambda)`$, where $`\Lambda`$ is the least fixed point of $`\alpha\mapsto\Omega_\alpha`$. Neither step uses additional axioms.

For the first step, [Tree.lagda.md](src/EBO/Tree.lagda.md) constructs a closed Brouwer tree `ψ₀ Λ` without using any ordinal notation, and Agda checks that the number `FGH (ψ₀ Λ) 99` defined from it terminates. For the second step, [Statement.lagda.md](src/EBO/Statement.lagda.md) states that this tree has the same ordinal value as EBO in the extended Buchholz notation, and [Proof.agda](src/EBO/Proof.agda) proves it.

The construction never compares subscripts. [Barrier.lagda.md](src/EBO/Barrier.lagda.md) gives the reason: if a type of subscripts extends the countable ones beyond all of them and can still compare any two subscripts below a common bound, then LPO holds.

The third step remains a long-term goal. For the proof-theoretic background on $`\Pi^1_1`$ transfinite recursion, see [Rathjen (2010, §§12 and 16)](https://eprints.whiterose.ac.uk/id/eprint/76751/).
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
