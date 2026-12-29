(* BSIM7_204.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12623075038 ops=487070 p=8 *)
Lemma bsim_204_00 : halts (TM_from_str "1RB0RA_0RC1RA_0LD1RB_0LE---_1LF1LE_1RG0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12623075038 ops=487070 p=8 *)
Lemma bsim_204_01 : halts (TM_from_str "1RB0RA_0RC1RA_0LD1RB_0LE---_1LF1LE_1RG0LG_1RC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703928 ops=487072 p=8 *)
Lemma bsim_204_02 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1LD0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.
