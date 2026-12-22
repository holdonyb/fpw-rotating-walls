# One plane wave and two rotating nodal walls

[中文](README.zh.md) · [Paper](docs/paper.en.pdf) · [Collected edition](docs/volume.en.pdf) · [中文合订本](docs/volume.zh.pdf) · [Lean verification](lean/README.md)

**Download v1.0.0** · [Source and reading set](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/fpw-rotating-walls-1.0.0.zip) · [English volume](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/volume.en.pdf) · [Interactive notes](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/lab.html) · [Theorem search](https://github.com/holdonyb/fpw-rotating-walls/releases/download/v1.0.0/search.html)

After extraction, run `python tools/check_release.py` to compare the files with [SHA256SUMS](SHA256SUMS). The [replay instructions](lean/README.md) explain how to check the proofs.

**For every fixed dimension $n\ge 3$, wavenumber $k>0$ and unit direction $d$, two distinct bounded sound-soft obstacles can have exactly the same complex far field in every observation direction for the single plane wave $e^{ikd\cdot x}$.** The obstacles may have multiple components. The components have regular real analytic boundaries and disjoint closures within each obstacle. Both exteriors are connected.

![A meridian section and its rotation about the axis](docs/figures/rotation.png)

A wave can vanish on a second closed surface outside the first wall. Replace the central component by the region bounded by that surface. Leave the passive components in place. The original total field still vanishes on every wall of the larger obstacle, so its restriction works for the second experiment. The work is in making both zeros exact at a finite radius with physical outgoing radiation.

Each component is homeomorphic to $B^2\times S^{n-2}$. In three dimensions this is the interior of a solid torus. **The construction leaves the single-component and all-ball questions open.** The pair may depend on the prescribed incident wave. The figure illustrates the geometry. It does not encode a numerical scattering solution.

The [stronger theorem](supplement/Labelled.lean) fixes a positive integer $m$ before the dimension and the illumination. Both obstacles can have $m+1$ components, with the same $m$ passive components and one replacement at the center. The [statement](supplement/CommonStatement.lean) spells out the quantifiers and the requirements on each component.

## Examine the claim

- Read the [standalone problem](lean/check/Neutral.lean) first. The only imports are from Mathlib. Its [matching proof](lean/check/Match.lean) uses Mathlib’s Laplacian, the unit sphere and uniform convergence of the physical far field.
- Compare the [original statement](lean/Rotating/Contract.lean) with the [unconditional theorem](bridge/AllDimensions.lean). The [acceptance test](lean/CheckAnswer.lean) uses `Rotating.all_dimensions` at the original type.
- Inspect the [verification record](docs/verification.md), [check outputs and source hashes](lean/evidence/README.md), or [recompile and replay](lean/README.md). The two endpoint formulations have both passed fresh replay with Lean 4.31.0.
- The [planar construction](https://github.com/holdonyb/fpw-two-walls) supplies a finite array. This repository includes the [154 planar source files](lean/planar-sources.json) it uses. The array is fixed before choosing the much larger radius of revolution.

## Two offline tools

Open the [interactive notes](docs/lab.html) in a browser after downloading the repository. Switch the toroidal component, move a probe, adjust the analytic width or reverse the order of the dimension-seven recurrence. The standing wave and tori illustrate the argument.

The [offline index](catalog/search.html) contains 11,790 declarations. Select English, search for “critical width” or `physical_scatter`, and explore types, direct references and selected paths from the main theorem. The [catalogue guide](catalog/README.md) explains repeated names, generated terms and source lines.

## Reading paths

Start with part 3 for the idea of replacing a wall, part 4 for the reduction to two variables or part 6 for the proof. Parts 7–9 focus on verification. The two languages cover the same topics. The Chinese paper includes additional calculations. The volumes have linked contents and section bookmarks.

| No. | Article | Read | Source |
| --- | --- | --- | --- |
| 1 | [Claim and scope](docs/results.en.md) | [PDF](docs/results.en.pdf) | [TeX](docs/tex/results.en.tex) |
| 2 | [What one wave can tell us](docs/background.en.md) | [PDF](docs/background.en.pdf) | [TeX](docs/tex/background.en.tex) |
| 3 | [School reader](docs/school.en.md) | [PDF](docs/school.en.pdf) | [TeX](docs/tex/school.en.tex) |
| 4 | [Undergraduate reader](docs/college.en.md) | [PDF](docs/college.en.pdf) | [TeX](docs/tex/college.en.tex) |
| 5 | [Proof walkthrough](docs/proof.en.md) | [PDF](docs/proof.en.pdf) | [TeX](docs/tex/proof.en.tex) |
| 6 | [Paper and proof](docs/paper.en.md) | [PDF](docs/paper.en.pdf) | [TeX](docs/tex/paper.en.tex) |
| 7 | [Endpoint estimate in dimension three](docs/supplement.en.md) | [PDF](docs/supplement.en.pdf) | [TeX](docs/tex/supplement.en.tex) |
| 8 | [Five challenges to the proof](docs/review.en.md) | [PDF](docs/review.en.pdf) | [TeX](docs/tex/review.en.tex) |
| 9 | [Reading the Lean proofs](docs/lean.en.md) | [PDF](docs/lean.en.pdf) | [TeX](docs/tex/lean.en.tex) |
| 10 | [Development and corrections](docs/history.en.md) | [PDF](docs/history.en.pdf) | [TeX](docs/tex/history.en.tex) |

## Additional material

The [Chinese mathematical audit](docs/unconditional-review.md) is available as an [eight-page PDF](docs/unconditional.zh.pdf) with [TeX source](docs/tex/unconditional.zh.tex). The [exterior analysis](docs/exterior-audit.md), [four-region proof](docs/weak-to-physical.md) and [energy method](docs/energy-to-chart.md) explain which steps differ between the paper and the Lean construction. See the [module index](docs/modules.md) and the [instructions for rebuilding the PDFs](tools/README.md).

This is an AI-assisted research project. The proof, review notes and verification runs belong to the same project. These materials make no claim of external peer review.
