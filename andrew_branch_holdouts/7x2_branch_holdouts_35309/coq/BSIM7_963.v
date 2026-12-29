(* BSIM7_963.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187185503670 ops=1790959 p=12 *)
Lemma bsim_963_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0RF_1RE0RA_1RF1RB_1LG0LF_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1790975). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58328023166 ops=1793031 p=12 *)
Lemma bsim_963_01 : halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1RC1LE_0LF0LC_1RA0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1793047). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58328023167 ops=1819863 p=12 *)
Lemma bsim_963_02 : halts (TM_from_str "1RB0LF_1RC0RC_1LB1RD_0RE0RB_1LF0LG_1LA1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1819879). vm_cast_no_check (eq_refl (Some true)). Qed.
