(* BSIM7_12506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69459906377 ops=29586127 p=12 *)
Lemma bsim_12506_00 : halts (TM_from_str "1RB0RD_1RC1LA_1RD1RA_1LE0LF_---0LB_0LG0RA_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29586143). vm_cast_no_check (eq_refl (Some true)). Qed.
