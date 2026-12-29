(* BSIM7_14605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28733876960685 ops=25281497 p=12 *)
Lemma bsim_14605_00 : halts (TM_from_str "1RB0RC_1RC0RB_0RD1RB_0LE1LD_1LF1LG_0LA0LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25281513). vm_cast_no_check (eq_refl (Some true)). Qed.
