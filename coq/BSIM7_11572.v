(* BSIM7_11572.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11572) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65650753202 ops=31336656 p=12 *)
Lemma bsim_11572_00 : halts (TM_from_str "1RB1RD_1LC0RA_0RA1LB_0LF1LE_1RG0LF_1LE1RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31336672). vm_cast_no_check (eq_refl (Some true)). Qed.
