(* BSIM7_8253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28125669849874 ops=38651574 p=8 *)
Lemma bsim_8253_00 : halts (TM_from_str "1RB---_1RC0RG_0RD0LC_1LE0RA_0LF1LB_1RA1LE_1RD1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38651590). vm_cast_no_check (eq_refl (Some true)). Qed.
