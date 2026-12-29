(* BSIM7_11857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115578005840489 ops=30643542 p=12 *)
Lemma bsim_11857_00 : halts (TM_from_str "1RB1LF_1RC0RF_1RD---_1RE0RB_1LF0RD_0LG0RA_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30643558). vm_cast_no_check (eq_refl (Some true)). Qed.
