# PREMIS → SysML

`../PCAAssurance.sysml` was generated from the Open PCA Pump assurance case authored in Argevide's
PREMIS, exported as JSON (`Open PCA Pump Assurance Case (Brian Larson).json`), in the TRUST-IT style
of `AssurancePremis` (SFS-library's `PREMIS` folder), a looser form of the SFS library's `Assurance` that
can hold an argument still being developed, as this one is.

Since 2026-12-28 `PCAAssurance.sysml` is the source. It is edited itself, no longer matches the export,
and is not to be regenerated. The export and these scripts are kept to show where it came from, and to
compare with a new export.

From this folder:

```bash
python3 json2tree.py "Open PCA Pump Assurance Case (Brian Larson).json" tree.json
python3 gen.py tree.json ../PCARequirements.sysml /tmp/from_premis.sysml
rm tree.json
```

- **json2tree.py** reads the export: a flat list of elements, each with a `label`, a `parent` label,
  a `type` (Claim, Strategy, Justification, Evidence, Context, Assumption, or none for a link), a
  `name`, an HTML `description`, an `address` (an evidence's file) and `isCounter`. It builds the
  tree, each element under its parent. A claim supported by evidence alone is a fact; one with no
  support stays a claim. It lists the claims without support, and the strategies without a premise or
  without exactly one rationale. Its `EDITS` table holds the
  changes made in SysML that the export doesn't have (the requirements are Draft 1.0.0, the TRUST-IT
  guide's location and text), so that they survive regeneration.
- **gen.py** writes the case. It maps requirement references to PCARequirements (with their renumbering
  since Draft 0.11, ICE now the network), references to the AADL architecture to the iPCA model
  (`COMPONENT`, `PACKAGE`):  each artifact is the pump's part, or a part def or package by its
  metaobject, and each location the SysML file that declares it. It also fills PREMIS's placeholders (`PH`). It prints what it mapped, and any
  requirement reference it couldn't.

`gen.py` won't write over an existing file. Write outside this repository, or Syside will find two
`PCAAssurance` packages. To bring in changes from a new PREMIS export, generate a file
from the old export and one from the new, and make the differences between them in `PCAAssurance.sysml`.
