(* BSIM7_3933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535191073937 ops=24476527 p=12 *)
Lemma bsim_3933_00 : halts (TM_from_str "1RB---_1LB1RC_0RG0RD_0RB1RE_1RA1LF_0LC0LG_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
