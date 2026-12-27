(* BSIM7_10405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49744331061287 ops=44418286 p=6 *)
Lemma bsim_10405_00 : halts (TM_from_str "1RB---_0RC1RG_0LD1RD_1LE0RB_1LF0LF_1RA0LF_1LC0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44418302). vm_cast_no_check (eq_refl (Some true)). Qed.
