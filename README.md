# Entanglement-Assisted Zero-Error Capacity: A Counterexample to Li–Zuiddam Conjecture 19
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24562494.svg)](https://doi.org/10.5281/zenodo.24562494)

This preprint presents a 112-vertex counterexample to Li–Zuiddam Conjecture 19, which asks whether the entanglement-assisted Shannon capacity of every classical confusability graph equals its Lovász number.

For the point graph $G$ of the elliptic quadric $Q^-(5,3)$, equivalently the generalized quadrangle $GQ(3,9)$, the paper proves

$$
\alpha_*(G^{\boxtimes n}) \leq (136/5)^n \qquad (n\geq 1),
$$

and hence

$$
\Theta_*(G) \leq 136/5 = 27.2 < 28 = \vartheta(G).
$$

The bound holds for every block length and arbitrary finite-dimensional shared entanglement in the zero-error code model. It is not a one-shot separation. The exact value of $\Theta_*(G)$ is not determined here.

**[Read the preprint (PDF)](paper/main.pdf)** · [LaTeX source](paper/main.tex) · [Original conjecture (Li and Zuiddam, 2021)](https://arxiv.org/abs/1810.00744)

## Main contributions

- A trace upper bound for entanglement-assisted zero-error codes that extends to all strong graph powers.
- An explicit fitting-matrix factorization for the 112-vertex graph, giving the upper bound $136/5$.
- Exact primal and dual semidefinite programming certificates for the Lovász number $28$.
- Python verification of the finite graph and rational certificates, together with a Lean 4 formalization of the matrix-model capacity separation.

This is a research preprint. Independent verification, corrections, and discussion are welcome.

## Reproduce the results

### Python: exact finite certificates

Python 3 is sufficient; no third-party packages are required. From the repository root, run:

```sh
python verify.py
```

Expected output:

```text
Verified GQ(3,9): 112 vertices, trace bound 136/5, Lovasz number 28.
```

The script enumerates the isotropic projective points over the field with three elements, verifies the graph identities, and checks the trace and theta certificates in exact arithmetic. It does not verify the general operator inequality on its own.

### Lean 4: formal proof

With [elan](https://github.com/leanprover/elan) installed, run:

```sh
cd lean
lake exe cache get
lake build
```

The project pins Lean 4.24.0 and mathlib. The principal files are:

| File | Contents |
| --- | --- |
| [`CapacityTraceBound.lean`](lean/QuantumOpen/CapacityTraceBound.lean) | Trace bound and tensor-power extension |
| [`CapacityQuadrangle.lean`](lean/QuantumOpen/CapacityQuadrangle.lean) | Graph construction and SDP certificates |
| [`StrictCapacityGap.lean`](lean/QuantumOpen/StrictCapacityGap.lean) | Operational supremum and `CapacityReview.strict_capacity_gap` |

The formalization covers the positive-matrix code model for arbitrary positive finite receiver dimension. The correspondence between that model and physical codes via purification and POVMs is given in the paper. The graph enumeration uses `native_decide`; the axiom report includes `Lean.ofReduceBool` and `Lean.trustCompiler` alongside the standard mathlib axioms.

### LaTeX

```sh
cd paper
tectonic main.tex
```

## Citation and contact

If you use the result, proof, certificates, or code in academic work, please cite:

> SMC. (2026). *A classical channel whose entanglement-assisted zero-error capacity is below the Lovász number*. Preprint.

```bibtex
@unpublished{SMC2026EntanglementCapacity,
  author = {SMC},
  title  = {A classical channel whose entanglement-assisted zero-error
            capacity is below the {Lov\'asz} number},
  year   = {2026},
  note   = {Preprint}
}
```

**Author:** SMC  
**Contact:** [changSM@buaa.edu.cn](mailto:changSM@buaa.edu.cn)

Please let me know how you use this work by emailing changSM@buaa.edu.cn or leaving a message in GitHub Issues or Discussions (if enabled). If you find it useful, please star the repository.

## Keywords

Entanglement-assisted zero-error capacity; entanglement-assisted Shannon capacity; Li–Zuiddam Conjecture 19; Lovász theta function; quantum information theory; strongly regular graphs; generalized quadrangles; elliptic quadric $Q^-(5,3)$; fitting matrices; Haemers bound; semidefinite programming; Lean 4; formal verification.
