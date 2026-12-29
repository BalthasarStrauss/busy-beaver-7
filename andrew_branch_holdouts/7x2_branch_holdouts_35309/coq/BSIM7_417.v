(* BSIM7_417.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38244368753 ops=754341 p=12 *)
Lemma bsim_417_00 : halts (TM_from_str "1RB1LG_1LC0LD_1RF1LD_0LE0RE_1RF0LA_1RB0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 754357). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78552075238 ops=774136 p=12 *)
Lemma bsim_417_01 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 774152). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27166103812 ops=779601 p=12 *)
Lemma bsim_417_02 : halts (TM_from_str "1RB0LC_1RC0RB_0LD1RB_1LF0RE_1LC---_0LA0LG_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 779617). vm_cast_no_check (eq_refl (Some true)). Qed.
