(* BSIM7_1496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41660394992894 ops=24243089 p=12 *)
Lemma bsim_1496_00 : halts (TM_from_str "1RB1LG_1RC1LB_1LD0RC_1LE0RB_1LG0LF_---0LD_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24243105). vm_cast_no_check (eq_refl (Some true)). Qed.
