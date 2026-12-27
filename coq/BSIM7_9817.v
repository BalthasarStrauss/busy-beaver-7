(* BSIM7_9817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72608457390400 ops=43037936 p=12 *)
Lemma bsim_9817_00 : halts (TM_from_str "1RB1RG_1RC1RB_0RD0RA_1RE---_1LF1LE_1RA0LE_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43037952). vm_cast_no_check (eq_refl (Some true)). Qed.
