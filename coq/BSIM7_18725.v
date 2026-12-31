(* BSIM7_18725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535191073925 ops=24476527 p=12 *)
Lemma bsim_18725_00 : halts (TM_from_str "1RB---_1LB1RC_0RF0RD_0RB1RE_1RA1LF_0LE0LG_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
