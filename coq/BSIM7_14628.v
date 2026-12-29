(* BSIM7_14628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22615274580 ops=25523635 p=12 *)
Lemma bsim_14628_00 : halts (TM_from_str "1RB1LC_0RC0LC_1RD0LA_0LE1RC_0RC1LF_0LE1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25523651). vm_cast_no_check (eq_refl (Some true)). Qed.
