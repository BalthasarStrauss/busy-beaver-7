(* BSIM7_961.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125984507 ops=1729081 p=12 *)
Lemma bsim_961_00 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1729097). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984484 ops=1729081 p=12 *)
Lemma bsim_961_01 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1729097). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984480 ops=1729081 p=12 *)
Lemma bsim_961_02 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1729097). vm_cast_no_check (eq_refl (Some true)). Qed.
