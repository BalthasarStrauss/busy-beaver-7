(* BSIM7_045.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 45) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65868857683581 ops=47128274 p=12 *)
Lemma bsim_045_00 : halts (TM_from_str "1RB1LG_1RC0LF_0RD0RC_1LD1LE_0LA0RF_1LB0LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47128290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140318763672 ops=47136944 p=12 *)
Lemma bsim_045_01 : halts (TM_from_str "1RB0LB_1RC0RB_1LD0LF_1LA0LE_1LC1LD_1LG0RD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47136960). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20170648350417 ops=47528392 p=12 *)
Lemma bsim_045_02 : halts (TM_from_str "1RB0LE_0RC---_0LD0RC_1RE1RF_1RC0LG_1LE0LA_0LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47528408). vm_cast_no_check (eq_refl (Some true)). Qed.
