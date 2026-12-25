(* BSIM7_1195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34308117152 ops=20802829 p=6 *)
Lemma bsim_1195_00 : halts (TM_from_str "1RB0RE_1LC---_1RD0LC_1RE1RA_1LG0RF_1LE0RC_1RF0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20802845). vm_cast_no_check (eq_refl (Some true)). Qed.
