(* BSIM7_960.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125984465 ops=1729080 p=12 *)
Lemma bsim_960_00 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE---_0LG1RF_0RE0RF_1LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1729096). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984464 ops=1729080 p=12 *)
Lemma bsim_960_01 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB1LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1729096). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984462 ops=1729080 p=12 *)
Lemma bsim_960_02 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1729096). vm_cast_no_check (eq_refl (Some true)). Qed.
