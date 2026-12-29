(* BSIM7_3488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87013699166850 ops=30682374 p=12 *)
Lemma bsim_3488_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1LE1RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
