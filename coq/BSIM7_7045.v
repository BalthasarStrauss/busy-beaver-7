(* BSIM7_7045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8424846745882 ops=34650794 p=12 *)
Lemma bsim_7045_00 : halts (TM_from_str "1RB0LG_1RC1RA_1RD0RC_1LE0RB_1LB0LF_1LF0LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34650810). vm_cast_no_check (eq_refl (Some true)). Qed.
