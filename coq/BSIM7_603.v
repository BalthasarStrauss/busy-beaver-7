(* BSIM7_603.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186789756761 ops=58402973 p=12 *)
Lemma bsim_603_00 : halts (TM_from_str "1RB1RD_1LC1LG_1LD0LB_1LE0LF_0RF1LD_0RA1RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58402989). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=343085380174 ops=58619352 p=12 *)
Lemma bsim_603_01 : halts (TM_from_str "1RB0LF_1RC1RA_0LD1LB_1RF1LE_1RB1LD_1RG1LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58619368). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156757486134 ops=59001236 p=12 *)
Lemma bsim_603_02 : halts (TM_from_str "1RB1LD_0LC1LF_1LE1RD_0RB0RC_1LG0LF_1LA1RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59001252). vm_cast_no_check (eq_refl (Some true)). Qed.
