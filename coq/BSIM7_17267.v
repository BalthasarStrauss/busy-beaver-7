(* BSIM7_17267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7176749855505 ops=24177259 p=6 *)
Lemma bsim_17267_00 : halts (TM_from_str "1RB1RC_0RC0LE_1RD0RA_1LE0RC_---0LF_1LG0LB_1LC0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24177275). vm_cast_no_check (eq_refl (Some true)). Qed.
