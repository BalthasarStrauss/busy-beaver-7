(* BSIM7_6168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86444281692 ops=94597708 p=4 *)
Lemma bsim_6168_00 : halts (TM_from_str "1RB1LF_0LC0LE_1LE0RD_1RC1RA_1LD0LB_---0LG_1RD1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 94597724). vm_cast_no_check (eq_refl (Some true)). Qed.
