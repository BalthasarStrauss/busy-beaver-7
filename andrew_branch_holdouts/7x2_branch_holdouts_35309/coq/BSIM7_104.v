(* BSIM7_104.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=14536738542 ops=433832 p=4 *)
Lemma bsim_104_00 : ~ halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA1LD_---1LA") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=14536738546 ops=433832 p=4 *)
Lemma bsim_104_01 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA1RG_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14536738546 ops=433832 p=4 *)
Lemma bsim_104_02 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA1RG_---1LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.
