(* BSIM7_11746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92284182782 ops=26595142 p=12 *)
Lemma bsim_11746_00 : halts (TM_from_str "1RB1RA_1LC0RC_1LG0LD_0LE0LF_1RE0RA_1RC1LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26595158). vm_cast_no_check (eq_refl (Some true)). Qed.
