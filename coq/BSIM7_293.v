(* BSIM7_293.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15678010499690 ops=30658425 p=12 *)
Lemma bsim_293_00 : halts (TM_from_str "1RB1RC_1LC1RF_1LE0LD_1LC0LC_0RA1RE_1LD1RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30658441). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427184885686 ops=48743248 p=12 *)
Lemma bsim_293_01 : halts (TM_from_str "1RB0RA_1LC0RA_0RE1LD_0LE---_0LF1LG_0LB0RA_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29203305469661 ops=52259678 p=4 *)
Lemma bsim_293_02 : halts (TM_from_str "1RB0LE_1RC0RA_0RD0LG_1LE---_1LF1RG_1LA0LF_0RC0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 52259694). vm_cast_no_check (eq_refl (Some true)). Qed.
