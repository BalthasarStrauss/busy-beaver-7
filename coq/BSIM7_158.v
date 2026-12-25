(* BSIM7_158.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64758849534911 ops=22706076 p=12 *)
Lemma bsim_158_00 : halts (TM_from_str "1RB1LG_1LC0RF_0LD1LC_1LE0LB_1RB0LA_1RB0RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22706092). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56303467031707 ops=30552494 p=12 *)
Lemma bsim_158_01 : halts (TM_from_str "1RB0LG_1RC0RB_0LD0RB_1LE1RD_1LF1LC_1LA0RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30552510). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50628684676364 ops=36086383 p=12 *)
Lemma bsim_158_02 : halts (TM_from_str "1RB0RG_0LC0RG_0LE1LD_1LC0LB_0LF0RF_1RG---_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36086399). vm_cast_no_check (eq_refl (Some true)). Qed.
