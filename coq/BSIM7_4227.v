(* BSIM7_4227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773918547907 ops=29471582 p=12 *)
Lemma bsim_4227_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LG0RD_0RD1LE_1LF---_0LC0LE_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471598). vm_cast_no_check (eq_refl (Some true)). Qed.
