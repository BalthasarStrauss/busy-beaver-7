(* BSIM7_241.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13580171006 ops=500363 p=12 *)
Lemma bsim_241_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580171008 ops=500363 p=12 *)
Lemma bsim_241_01 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10185473977 ops=500372 p=12 *)
Lemma bsim_241_02 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500388). vm_cast_no_check (eq_refl (Some true)). Qed.
