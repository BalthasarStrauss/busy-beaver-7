(* BSIM7_7761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221424823563670 ops=30039672 p=12 *)
Lemma bsim_7761_00 : halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LA0LE_0RG0LC_1RA---_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30039688). vm_cast_no_check (eq_refl (Some true)). Qed.
