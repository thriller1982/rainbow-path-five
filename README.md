# Five-edge rainbow paths at average degree five

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24894179.svg)](https://doi.org/10.5281/zenodo.24894179)

By **[thriller1982](https://github.com/thriller1982)**.

For a nonempty finite simple bipartite graph containing no K₂,₃ as a
subgraph, average degree at least five forces a five-edge rainbow simple
path in every proper edge-coloring. In particular this holds in every
subgraph of every hypercube, with no restriction on how colors are shared.
A five-edge simple path has six distinct vertices. The six-edge problem
is outside this project.

- [Chinese proof and source comparison](proof-zh.md)
- [English paper](paper-en.pdf) · [中文论文](paper-zh.pdf) · [LaTeX sources](paper/)
- Lean graph model: finite duplicate-free vertex list, symmetric loopless
  adjacency with endpoints in the vertex list, symmetric colors, and
  properness as local injectivity. The degree-sum definition of average
  degree uses the number of listed vertices, including isolated vertices.
- The Python scripts and logs are auxiliary checks, not inputs to the proof.
  The original cloud ZIP preserves its own historical report and manifest.

## Local verification

In PowerShell with Lean 4.14.0 available, run `.\verify.ps1 -Clean`. The script uses the adjacent `Enter-Lean.ps1`
if present. It checks imports and proof escape hatches, compiles in dependency
order with one Lean thread and the 1024 MiB limit, then audits the named
declarations in `Audit.lean` at trust level zero. Build logs and peak
working sets go under `.build-logs`. It does not publish or push anything.

Source code and verification scripts: [MIT](LICENSE). Papers and
documentation: [CC BY 4.0](LICENSE-DOCS).

## Citation

Cite the v1.0.0 source code and bilingual papers using the Zenodo version DOI [10.5281/zenodo.24894179](https://doi.org/10.5281/zenodo.24894179).

## How to cite

**thriller1982** ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)). Cite the archived version via [DOI 10.5281/zenodo.24894179](https://doi.org/10.5281/zenodo.24894179) or use [CITATION.cff](CITATION.cff).
