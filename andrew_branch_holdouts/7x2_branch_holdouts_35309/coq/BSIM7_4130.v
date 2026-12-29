(* BSIM7_4130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131616630266550 ops=44488982 p=7 *)
Lemma bsim_4130_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1RD_---0LE_1RC1LF_1LE0LB_1RA1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44488998). vm_cast_no_check (eq_refl (Some true)). Qed.
