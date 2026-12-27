(* BSIM7_8186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2763355095312 ops=38252765 p=12 *)
Lemma bsim_8186_00 : halts (TM_from_str "1RB0RC_0LC0RC_0RA0RD_1LE1RA_1LF0LB_0LC0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38252781). vm_cast_no_check (eq_refl (Some true)). Qed.
