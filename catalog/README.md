# Theorems and dependencies

[中文](README.zh.md) · [Home](../README.md) · [Search](search.html) · [By module](modules.md) · [Verification](../docs/verification.md)

Download and extract the repository. Open `catalog/search.html` in a browser and choose English. Search also works offline with just that HTML file. Keep the directory layout for local source links. The GitHub preview of an HTML file displays source.

## Starting points

- Search `all_dimensions` for the original result and its direct dependencies. Follow `Rotating.Shape.matched` to the proof for each dimension with a fixed apparatus.
- Search “critical width”, select `input_limit` and choose “From main theorem”. The path goes through `matched_in_arena`. The ball of shapes has radius independent of the radius of revolution.
- Search `physical_scatter` for physical radiation and `rotate_chart` for the angular identity.
- Search `ScatteringTest.rejected` for the refutation of uniqueness formulated with equality of closures. It uses the main theorem, reversing the direction of the previous examples.

## What the catalogue counts

[DeclIndex](../tools/DeclIndex.lean) reads Lean’s compiled environment to generate the [declaration catalogue](declarations.json). Of 475 audited modules, 470 contribute declarations and five are import roots. The 11,790 entries include 9,337 theorem declarations and include compiler-generated items. There are 11,763 distinct names. Twenty names occur in more than one module. Their displayed types agree.

Each entry records its name, type, module, source line and project constants used. For 4,782 entries without a supplied source line, the line is zero. Dependencies are resolved by constant name. For a repeated target, the reference points to the first entry in module-name order and the occurrences are linked. The 84,414 references include constants in types and bodies. Only local dependencies are shown. A reference does not imply that a lemma is indispensable to every possible proof.

There are 35 highlights with bilingual labels. For 28 of these, `routes` records one shortest reference path from the main theorem, including the path of length zero. The standalone comparison and the refutation of uniqueness follow the main theorem. The [import graph](../docs/modules.md) organizes the proof by source file instead.

## Rebuild

Complete the [Lean build](../lean/README.md), then run these commands from the repository root.

```sh
cd lean
lake env lean --root=../tools -DautoImplicit=false -DwarningAsError=true ../tools/DeclIndex.lean
cd ..
python tools/build_index.py
python tools/build_index.py --check
```

`DeclIndex.lean` is an optional tool outside the proof project. No proof imports it. The consistency check uses the local export if present. Without that export it checks the published JSON, source hashes, dependency paths and HTML page for agreement.
