(* BSIM7_688.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301595346990 ops=27083432 p=12 *)
Lemma bsim_688_00 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LE0RG_1LA0LE_1RA1LB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26656175662349 ops=27139717 p=12 *)
Lemma bsim_688_01 : halts (TM_from_str "1RB1RE_1LC0RC_0LG0LD_0RE0LB_0LF---_1RA0RA_0RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24647777604 ops=27224143 p=8 *)
Lemma bsim_688_02 : halts (TM_from_str "1RB0RE_0LC1RF_0RA1RD_1LE---_1LF0LE_0RG1RC_1RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27224159). vm_cast_no_check (eq_refl (Some true)). Qed.
