(* BSIM7_3476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152678125332 ops=30682374 p=12 *)
Lemma bsim_3476_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE0RG_0LA0LB_1RA1RC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
