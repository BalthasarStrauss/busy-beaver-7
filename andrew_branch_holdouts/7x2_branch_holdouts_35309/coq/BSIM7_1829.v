(* BSIM7_1829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1969923257902 ops=6037212 p=12 *)
Lemma bsim_1829_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6037228). vm_cast_no_check (eq_refl (Some true)). Qed.
