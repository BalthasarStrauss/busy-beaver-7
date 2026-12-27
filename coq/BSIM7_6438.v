(* BSIM7_6438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171856755490603 ops=27923216 p=9 *)
Lemma bsim_6438_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0LG_0RE0LB_1RF0LF_1LC0LC_1LF0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27923232). vm_cast_no_check (eq_refl (Some true)). Qed.
