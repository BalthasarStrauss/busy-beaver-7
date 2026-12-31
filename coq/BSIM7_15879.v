(* BSIM7_15879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79594734148637 ops=23843862 p=8 *)
Lemma bsim_15879_00 : halts (TM_from_str "1RB0RG_1RC1RF_1LD1LE_1LB0LD_0RA1RE_1RB1RC_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23843878). vm_cast_no_check (eq_refl (Some true)). Qed.
