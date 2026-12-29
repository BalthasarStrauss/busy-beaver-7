(* BSIM7_866.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123121660300 ops=1547597 p=12 *)
Lemma bsim_866_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_0LF0LC_1LA0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900914254 ops=1547597 p=12 *)
Lemma bsim_866_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1LF0LC_1RE0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273642 ops=1547597 p=12 *)
Lemma bsim_866_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1LF0LC_1RE1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.
