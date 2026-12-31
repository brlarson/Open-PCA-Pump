# Open PCA Pump

A model of the Open PCA (patient-controlled analgesia) Pump in SysML v2, with the formal semantics
of [SFS](https://github.com/brlarson/SFS-library) (Supplemental Formal Semantics). Its behavior is
specified with `@Assert` formulas, and the specifications are proved in Lean 4. The final theorem is
`WholeSystem.OpenPCA_correct`: every thread meets its specification, and every connection between
components carries what its receiver assumes.

## What's here

| | |
|---|---|
| `iPCA_*.sysml` | The pump: its context, hardware, power, safety, security, control panel, drug library, event log and operation threads, in AADL++ (SysML v2 with AADL's components). The threads' state machines carry the `@Assert` specifications. |
| `Platform/` | The medical-device platform the pump refines. |
| `PCARequirements.sysml`, `PCAStakeholder.sysml`, `PCAUseCase.sysml`, `PCAScenarioVariables.sysml` | The natural-language requirements, the stakeholders and their goals, and the use cases. |
| `PCASpecifications.sysml` | Each formal specification (`@Assert`) with the requirement it expresses, the part or port that implements it, and the theorems that prove it. |
| `PCAVerification.sysml` | How each numbered requirement is to be verified:  one or more cases of the SFS library's Verification Capture Point (`VCP`), with the criterion that decides each, and the theorems and proof obligations that bear on it. The tests, inspections and demonstrations have not been done. |
| `iPCA_Error_Model.sysml`, `Hazards/` | What can fail in the pump and what comes of it, in place of the AADL model's EMV2 annexes, and the functional hazard assessment, failure modes and effects analysis and fault trees that `python3 Hazards/analyze.py` derives from it (`Hazards/README.md`). Not reviewed by a clinician or risk manager, and no probabilities:  the model's failure rates are arbitrary. |
| `FINDINGS.md` | The errors that linking these artifacts to each other found, how each was found, and what was done. |
| `PCAAssurance.sysml`, `PREMIS/` | The assurance case, using SFS-library's `AssurancePremis`, and the export from Argevide's PREMIS it began as (see `PREMIS/README.md`). |
| `BossConformance.sysml` | How the Boss thread's state machine follows the Normal Operation use case. |
| `UCM/pca.jucm` | The use case maps. |
| `PO/` | The proof obligations (`<thread>_<n>.po`), generated from the model by the SFS Proof Assistant. |
| `Lean/` | Their Lean 4 theorems and proofs: `<thread>_<n>.lean` from each `.po`; `<thread>.lean`, each thread correct; `SYS.lean`, the components' connections; `WholeSystem.lean`, `StopPump.lean`, `StopButton.lean`, `NetworkKVO.lean`, `Flushing.lean`, `InfusionRate.lean`, `Values.lean`, `FlowCheck.lean`, `AlertSequence.lean`, `ReservoirVolume.lean`, `Inactivity.lean` (an inactive clinician authenticated again before infusion), `PowerOn.lean` (from the power switch to infusing, and the buttons), `HazardsAnswered.lean` (every hazard answered, and how soon) and `NotTooSoon.lean`, properties of the whole pump; `ModelExists.lean`, that its assumptions can all hold; `PrimeTimeout.lean` and `Timeouts.lean`, runs that take each of its timeouts (`Timeline.lean`, what those runs are made of); `VolumeDelivered.lean`, that a clinician's bolus delivers the prescribed volume, interrupted or not. |

The threads are `PCA` (rate controller), `PBC` (patient bolus checker), `PC` (prescription
checker), `AT` (alarm), `DL` (drug library), `EL` (event log), `FL` (failure LED), `PWC` (power
control), `MDW` (maximum drug per hour watcher), `FRC` (flow rate checker), `ASG` (alarm
signals), `ASW` (alert sequence watcher), `CBA` (clinician bolus authorizer), `RVT` (reservoir
volume tracker), `CRA` (clinician reauthenticator) and `BT` (the boss, which takes the clinician
through normal operation).

## Installing

Clone this repository, the SFS library and the AADL-Library side by side. The relative paths in
`syside.toml` assume they are:

    git clone https://github.com/brlarson/Open-PCA-Pump.git
    git clone https://github.com/brlarson/SFS-library.git
    git clone https://github.com/Systems-Modeling/AADL-Library.git

### Checking the model with Syside

Install [Syside](https://syside.sensmetry.com) from Sensmetry: the VS Code extension to read and edit
the model, or the `syside` command-line tool to check it. `syside.toml` puts the SFS library in place
of the standard library and adds the AADL-Library and AADL++. In the `Open-PCA-Pump` folder, run:

    syside check .

Syside 1.1.0's command-line check reports four errors in `iPCA_Power.sysml` (`No Feature named
'itm'` / `'value'`, lines 257 and 259). They are false, from a Syside bug, and the VS Code extension
doesn't show them. The bug depends on the order the files are read in: a `meta` reference to a part
definition, made from another file read first, stops an `assign` target in an `if` from resolving.

### Using the standard library instead

The model can also be checked against the standard library, OMG's `sysml.library`, without SFS's
changes to it. It still needs twelve of the SFS library's own files, four small edits, and
AADL-Library, AADL++ and `AssurancePremis` as before.

This changes five of the model's files, so do it in a second clone. The commands are for macOS or
Linux.

1. Clone the pump again, beside the first, and work in that folder:

       git clone https://github.com/brlarson/Open-PCA-Pump.git Open-PCA-Pump-std
       cd Open-PCA-Pump-std

2. Copy the SFS files that the pump uses into a folder of their own, beside the others:

       mkdir ../SFS-additions
       for f in Assert.sysml AssertKinds.sysml Assertion.kerml DispatchTriggers.kerml Domain.kerml \
           FlatStates.sysml ItemPortInterface.sysml Regions.kerml Specifications.sysml \
           Tangibility.kerml UseCaseConformance.sysml VCP.sysml; do
         cp "../SFS-library/sysml.library/SFS library/$f" ../SFS-additions/
       done

3. In three of the copies, remove what depends on features that SFS adds to the standard library
   (`Base::noValue`, `Occurrence::frameOfReference`, `TransitionPerformance::waitsForGuard`):

       perl -ni -e 's/ default noValue as Region//; print unless /import Base::noValue;/' ../SFS-additions/Tangibility.kerml
       perl -ni -e 'print unless /and o\.frameOfReference == /' ../SFS-additions/Regions.kerml
       perl -ni -e 'print unless /:>> waitsForGuard = true;/' ../SFS-additions/FlatStates.sysml

4. In the pump, convert the clock's time to an `Instant`. In SFS, `Clock::currentTime` is one; in
   the standard library it is a number. Several threads read it, and the timer in UC3:

       perl -pi -e 's/localClock\.currentTime/instant(localClock.currentTime as TimeInSeconds)/ unless /being now/; s/import Domain::seconds;/import Domain::*;/' iPCA_Operation_Threads.sysml iPCA_Boss.sysml iPCA_Safety.sysml PCAUseCase.sysml

5. In `syside.toml`, delete the `std` line, so that Syside uses the standard library that comes with
   it, and add the new folder to `include`:

       perl -ni -e 's/^include = \[/include = ["..\/SFS-additions", /; print unless /^std = /' syside.toml

6. Check it:

       syside check .

Syside 1.2.0 then reports no errors. To use a copy of
[SysML-v2-Release](https://github.com/Systems-Modeling/SysML-v2-Release) rather than the library that
comes with Syside, set `std` to its `sysml.library`. With release 2026-07, Syside 1.2.0 reports two
errors in the library's own `Occurrences.kerml`, and none in the pump. Other tools have not been
tried.

**What this does and doesn't give.** It checks the model's names, types and structure. The meaning
is then the standard library's, not SFS's: an expression is a performance rather than an immediate
value, and nothing says that a dispatch transition waits for its guard. The `@Assert` formulas can
stay, as they are metadata, but the proofs in `Lean/` are about the model under SFS and don't carry
over.

### Checking the proofs with Lean

Install Lean with [elan](https://github.com/leanprover/elan), Lean's toolchain manager. Lake comes with it.
`lean-toolchain` names the Lean version, and elan installs it the first time it is used here. Then,
in the `Open-PCA-Pump` folder:

    lake exe cache get
    lake build

`lake build` fetches the SFS library's `Lean4SFS` folder (`lakefile.toml`, `require SFS`), and
through it Mathlib. `lake exe cache get` downloads Mathlib's compiled files so they aren't built
here (that takes an hour or more). Then `lake build` checks every proof in `Lean/`. Lean would warn
of any proof left as `sorry`, and there are none.

The `.po` files and the statements in `Lean/<thread>_<n>.lean` are generated by the SFS Proof
Assistant, which is not public. The proofs are checked by Lean alone.

### Viewing the use case maps with jUCMNavPlus

`UCM/pca.jucm` opens in [jUCMNavPlus](https://github.com/JUCMNAV/jUCMNavPlus), an Eclipse plug-in
for Use Case Maps. Install it into Eclipse from its update site,
`https://jucmnav.github.io/jUCMNavPlus/` (Help → Install New Software…). Then import this folder as
a project, and open `pca.jucm`.

## License

Eclipse Public License 2.0 (`LICENSE`).
