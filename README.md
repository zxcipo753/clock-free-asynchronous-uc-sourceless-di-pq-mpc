# Asynchronous Sourceless Device-Independent Post-Quantum Multi-Party Computation

Qian Peng and Peiwei Wu · Version 1.0.0 · January 1, 2027

For correspondence, contact [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

This release contains the manuscript and a deterministic Python verifier. The manuscript studies public authenticated links, arbitrary finite delays and up to `k − 1` permanent adaptive corruptions among `k ≥ 3` parties. A missing packet can leave an output pending indefinitely, including when a party has privately detected a failure.

## Security interfaces

| Result | Resources and observation | Scope |
| --- | --- | --- |
| Theorem A | Plain decisional LWE, 0 CRS / 0 QROM, no coin service. The simulator has reversible access to specified closed response circuits. | One terminal observation or sequential calls with adaptive inputs at completed boundaries. Only the last started call may be unfinished. |
| Theorem B1 | A live plain-model interface and an efficient honest service schedule. | The private multiplexer requires `2δ + 2ε_S + ε_T ≥ 1/2`, including honest delivery error. |
| Theorem B2 | Decisional LWE and a local public-randomness register for each transfer position. Only the receiver can trigger the first draw. | One straight-line simulator handles fully interleaved computational UC at the specified interfaces. |

The controllers trust their private coins, isolation, atomic transitions and irreversible erasures. The quantum source is untrusted. Multiple calls use a pre-provisioned bank of distinct commuting ports in an arbitrary joint normal state. At its first data turn each controller acquires and retires all its ports. The subsequent tests, short images and extraction choices occupy separate rounds.

The manuscript also proves the silent-sender bound `2ε + β ≥ 1` and the sharp ordering cost `(2R + 1)k(k − 1)/2` for the stated point-to-point model, including zero-error randomized and quantum controllers. It characterizes local recovery by centrality of the within-outcome operator products and proves the minimax pinching loss `1 − 1/d`.

## Run the finite checks

Use Python 3.9 or later from this directory. The verifier uses only the standard library and reads no input files.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

A successful run exits with status 0 and ends with `PASS finite checks only`. The reported counts include 56,107 reachable network states, 2,905 packet windows, 415 echo installations and 512 adaptive gate and output histories. The verifier also checks registration, erasure, array compression, reflection, recovery, bilinear collisions, hybrid bounds and single-trigger behavior.

These finite calculations do not establish LWE hardness, general Type III statements or the asymptotic security theorems. The protocol specification and proofs are in [main.tex](main.tex). All references are embedded in that file.

## Citation and license

Use [CITATION.cff](CITATION.cff) for software citation and [.zenodo.json](.zenodo.json) for the release metadata. The identifiers for the authors' earlier works refer to those works alone.

Released under the [MIT License](LICENSE). Copyright © 2027 Qian Peng and Peiwei Wu.
