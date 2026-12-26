(* BSIM7_1535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23521423489427 ops=20918345 p=12 *)
Lemma bsim_1535_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_0LF0RD_0LC0LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20918361). vm_cast_no_check (eq_refl (Some true)). Qed.
