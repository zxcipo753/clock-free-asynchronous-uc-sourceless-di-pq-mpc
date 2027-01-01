# Clock-Free Asynchronous Live-UC Sourceless Device-Independent Post-Quantum MPC with Adaptive Corruptions

**Qian Peng and Peiwei Wu** · v1.1.0 · January 1, 2027 · MIT

This release updates Zenodo concept **25862637** in place. The original asynchronous preprint, [v1.0.0](https://doi.org/10.5281/zenodo.25862638), was first published on January 1, 2027. That DOI identifies the earlier release.

## Results

An honest party retires its helper role in the atomic local operation $H_i$. It erases the helper copies and freezes a public outbox. A takeover immediately afterwards is late, even before the first packet leaves the site.

| Result | Scope |
| --- | --- |
| Theorem 1, personal deadlines | A downward-closed family of allowed early losses is feasible exactly when no two members cover the parties ($Q_2$). For a threshold, $2t < k$ early permits up to $k-1$ total losses as parties retire. |
| Theorem 2, multiple invocations | One input-independent preparation and one joint device invocation per site support polynomially many arbitrarily interleaved calls. Each call consumes a separate slice of stock. |
| Theorem 3, public markers | If $b(m)$ caps total losses after $m$ distinct authors mark, start at $u_0=b(0)$ and iterate $u_{r+1}=b(u_r)$. Feasibility is equivalent to $2u_\infty < k$. |
| Pending outputs | For binary copying, $2\varepsilon+\beta\ge 1$ when $\varepsilon$ bounds honest error and $\beta$ bounds the probability of remaining pending on silence. An explicit abort counts as a decision. |

The live-UC simulation is statistical. It uses no common reference string, random oracle, trusted quantum source, rewinding or computational assumption. The model assumes authenticated public links, independent controller coins, isolated one-use ports, atomic local updates and irreversible erasures. Honest completion requires ideal equipment and fair service. Selective abort is allowed, and withholding can leave a call pending.

The [synchronous rushing MPC paper](https://doi.org/10.5281/zenodo.25860001) treats a separate scheduling model. The manuscript also cites the [batch transfer paper](https://doi.org/10.5281/zenodo.25859495) and [arXiv:2612.22955v1](https://arxiv.org/abs/2612.22955v1).

## Package

- [main.tex](main.tex) contains the complete manuscript and its embedded bibliography.
- [verify.py](verify.py) runs deterministic finite checks using only the Python standard library.
- [CITATION.cff](CITATION.cff) gives the software citation and author identifiers.
- [LICENSE](LICENSE) contains the MIT license.

## Reproduce the checks

Use Python 3.8 or newer. From the directory containing the script, run

```sh
python3 -I -B verify.py
```

The verifier needs no input files, network access or additional packages. Keep assertions enabled. A successful run exits with status 0 and ends with

```text
PASS 35 deterministic finite test groups
```

The checks enumerate small packet schedules, retirement histories, marker policies, selector scores and silent decision laws. They also test finite operator examples, sharing identities, shifted lookups, checked products, exposure orders, interleaved reports and resource counts. The normal-state bounds, asymptotic estimates, universal converse and composition proof are analytic.

## Typesetting and citation

The manuscript uses the standard LaTeX article class with Latin Modern, AMS mathematics, booktabs, tabularx, geometry, microtype and hyperref. The bibliography is inline. A local pdfLaTeX build uses two passes on `main.tex` to resolve the contents and cross-references.

For software attribution use [CITATION.cff](CITATION.cff). Correspondence goes to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
