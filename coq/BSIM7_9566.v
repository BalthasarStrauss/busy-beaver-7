(* BSIM7_9566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43825123821029 ops=42696678 p=12 *)
Lemma bsim_9566_00 : halts (TM_from_str "1RB1RD_1LC1LE_0RF0RA_1LB1RC_0LB0RA_---1RG_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42696694). vm_cast_no_check (eq_refl (Some true)). Qed.
