(* BSIM7_433.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547750259524 ops=26803983 p=12 *)
Lemma bsim_433_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0RB_1RB1LF_0LB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=143048755868942 ops=34400422 p=12 *)
Lemma bsim_433_01 : halts (TM_from_str "1RB1RG_1LC0LE_1RF1LD_1LA1LD_1LB1LE_0RA0RF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34400438). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512634404252 ops=48110405 p=12 *)
Lemma bsim_433_02 : halts (TM_from_str "1RB0RC_0RC1LA_0LD0RA_1LE0RA_1RC0LF_0LG---_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
