(* BSIM7_540.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139813207121 ops=1084171 p=12 *)
Lemma bsim_540_00 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC0RA_0RF1LA_1LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084187). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744932918 ops=1084172 p=12 *)
Lemma bsim_540_01 : halts (TM_from_str "1RB1LD_1LC---_0LA0RA_1RE0LE_1LF0RE_0LG0LB_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084188). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744136490 ops=1084172 p=12 *)
Lemma bsim_540_02 : halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LE0RD_0LF0LB_0RG1LC_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084188). vm_cast_no_check (eq_refl (Some true)). Qed.
