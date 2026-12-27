(* BSIM7_9870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75602963353585 ops=43217389 p=8 *)
Lemma bsim_9870_00 : halts (TM_from_str "1RB1RF_1RC1LG_1LD1LF_---0LE_1LB1RC_0RA1RF_1LC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43217405). vm_cast_no_check (eq_refl (Some true)). Qed.
