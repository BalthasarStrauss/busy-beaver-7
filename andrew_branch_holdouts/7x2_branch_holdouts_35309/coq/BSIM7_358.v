(* BSIM7_358.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17679139671 ops=686214 p=12 *)
Lemma bsim_358_00 : halts (TM_from_str "1RB0LF_1RC1RG_1LD0RD_1RG0LE_1LC1LF_0LA---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 686230). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17678859354 ops=686214 p=12 *)
Lemma bsim_358_01 : halts (TM_from_str "1RB0LG_1RC1RG_0LD1LC_1RG1LE_1LC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 686230). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23571648958 ops=686214 p=12 *)
Lemma bsim_358_02 : halts (TM_from_str "1RB0LG_1RC1RG_0LD1LC_1RG1LE_1RC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 686230). vm_cast_no_check (eq_refl (Some true)). Qed.
