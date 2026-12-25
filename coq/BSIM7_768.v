(* BSIM7_768.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1331453896647 ops=40033593 p=9 *)
Lemma bsim_768_00 : halts (TM_from_str "1RB0RG_1RC0LF_1RD1RF_1LE0LD_1LA1LD_0RA0RB_---1LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40033609). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28645760400726 ops=40106903 p=8 *)
Lemma bsim_768_01 : halts (TM_from_str "1RB1RA_1LC0RA_0LF0RD_0LG1LE_1LC0LD_1RA1LD_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40106919). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29287646447 ops=40140480 p=12 *)
Lemma bsim_768_02 : halts (TM_from_str "1RB1RG_1LC1RD_0RB1LB_0RA0LE_1LG0LF_1LD---_0RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40140496). vm_cast_no_check (eq_refl (Some true)). Qed.
