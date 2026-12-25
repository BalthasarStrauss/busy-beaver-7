(* BSIM7_103.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134900450420352 ops=57946091 p=12 *)
Lemma bsim_103_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LA0LD_1LA0LG_1RB1LF_0RB0RA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57946107). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97374604874 ops=65854273 p=12 *)
Lemma bsim_103_01 : halts (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC0RD_0LF---_0LG1LG_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65854289). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194293807580 ops=72233995 p=12 *)
Lemma bsim_103_02 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0RE0LE_1RF1LB_1LG1RF_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72234011). vm_cast_no_check (eq_refl (Some true)). Qed.
