(* BSIM7_1634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=561858296250 ops=3785352 p=12 *)
Lemma bsim_1634_00 : halts (TM_from_str "1RB0RF_1RC1RA_0RD0LG_1RE0RC_1LF1LE_1RB0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3785368). vm_cast_no_check (eq_refl (Some true)). Qed.
