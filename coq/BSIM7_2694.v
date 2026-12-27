(* BSIM7_2694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17223729698757 ops=23962048 p=12 *)
Lemma bsim_2694_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LE0RD_0LE1LB_1RA1LF_---0LG_0LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23962064). vm_cast_no_check (eq_refl (Some true)). Qed.
