(* BSIM7_642.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31534605241648 ops=24135543 p=12 *)
Lemma bsim_642_00 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LA_1LE1RB_0LA0LE_1RG---_0RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24135559). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92105634251015 ops=24222734 p=12 *)
Lemma bsim_642_01 : halts (TM_from_str "1RB0LB_1RC1LB_0RD1LA_1RE0RA_1RF1LE_1LB1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24222750). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61824593635078 ops=24394740 p=12 *)
Lemma bsim_642_02 : halts (TM_from_str "1RB1RE_1LC---_1RG0RD_1RF1LE_1LD0LE_1LE0RC_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24394756). vm_cast_no_check (eq_refl (Some true)). Qed.
