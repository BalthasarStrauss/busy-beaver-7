(* BSIM7_320.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35631001105 ops=629859 p=12 *)
Lemma bsim_320_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1LE1LD_1RF0LC_1LA0RG_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 629875). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13792369907 ops=630705 p=12 *)
Lemma bsim_320_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_0LA1LE_1LE0LG_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 630721). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13792369907 ops=630705 p=12 *)
Lemma bsim_320_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_0LA1LE_1LE0LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 630721). vm_cast_no_check (eq_refl (Some true)). Qed.
