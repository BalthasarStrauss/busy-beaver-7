(* BSIM7_7839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68344059264437 ops=32180244 p=12 *)
Lemma bsim_7839_00 : halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_1LE0RC_0LB0LF_1LD1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32180260). vm_cast_no_check (eq_refl (Some true)). Qed.
