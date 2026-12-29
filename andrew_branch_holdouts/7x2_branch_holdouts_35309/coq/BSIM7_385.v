(* BSIM7_385.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025623341 ops=706049 p=12 *)
Lemma bsim_385_00 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025623341 ops=706049 p=12 *)
Lemma bsim_385_01 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_385_02 : halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RA0LA_1RF0RE_1LG0RB_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.
