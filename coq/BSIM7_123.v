(* BSIM7_123.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=236339294179 ops=51656827 p=12 *)
Lemma bsim_123_00 : halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1RC_1LA1LD_0RG1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51656843). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=141944537713462 ops=52463617 p=9 *)
Lemma bsim_123_01 : halts (TM_from_str "1RB1LG_1LC1RA_1LA1LD_1RC0RE_0LB0LF_1LE1RF_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 52463633). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=324529966740292 ops=54264755 p=12 *)
Lemma bsim_123_02 : halts (TM_from_str "1RB1LF_0RC1RB_1RD1RD_1LE1RG_1RF1LF_1LA0LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54264771). vm_cast_no_check (eq_refl (Some true)). Qed.
