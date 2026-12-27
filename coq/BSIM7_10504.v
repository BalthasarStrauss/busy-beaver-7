(* BSIM7_10504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23456399068752 ops=44738033 p=12 *)
Lemma bsim_10504_00 : halts (TM_from_str "1RB1LA_0RC0RA_0RD---_1LE0LB_1LE1LF_1LG0LG_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44738049). vm_cast_no_check (eq_refl (Some true)). Qed.
