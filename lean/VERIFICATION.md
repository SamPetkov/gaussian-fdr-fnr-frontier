# Verification on 17 December 2026

Lean 4.31.0 elaborated the 8 proof modules in `GaussianFdrFnr/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`GaussianFdrFnr.lean`](GaussianFdrFnr.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 58 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
a3529aa9b9179eec84fa13f1f4f6e7216ccc8ca41fb6be65bbe520ecb3ab0c2c  CheckAxioms.lean
93ec24851469560dbcaecb51f90dc1e2120cebbc25661af8e753ae27061203f3  GaussianFdrFnr.lean
df6783a6e08d68f3e4a1570ff4371b748e0e910dcd50ff0f8d680be85fe101b6  GaussianFdrFnr/FactorStability.lean
fcc4880d707726aea04e9e866472ea4ac753a47ee7bc2bcc8a4e753f7c3a74fa  GaussianFdrFnr/FiniteSample.lean
a7205b369c53034d3fa6e58c62c28f2c797a808ec538a17dfe2f22bbcd112558  GaussianFdrFnr/Frontier.lean
8f5870bdcaf53cb4dbe1e61b49f841af5f9f92574a2f3ef0ff6adc226c141934  GaussianFdrFnr/Normal.lean
2156f155e977932dd84c4c584bf975c96efddc1ce68fbbbec988e68838924b38  GaussianFdrFnr/OracleCurve.lean
03378df02bf3f1de063f079530663e65bb65274deb1bb289b80885e561ee4701  GaussianFdrFnr/SeparableGap.lean
2838fe4800acae9c72b6a5b33a1ebb57afd2c74ed7998b27d9a7222301a43c48  GaussianFdrFnr/Spectrum.lean
e70f2522bca6be5591aa35380c491b8581c123d93feaa30f1c3445df945f844c  GaussianFdrFnr/Witness.lean
7268d597e71d4f6c947fdd2a3a845a1f2d87b9d387bf36dbc82352001a1ab592  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
