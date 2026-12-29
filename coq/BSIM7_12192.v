(* BSIM7_12192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175133628921 ops=35515802 p=12 *)
Lemma bsim_12192_00 : halts (TM_from_str "1RB0LG_1RC1RA_0LD0RB_1LE1LD_1LF0LB_0LA---_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35515818). vm_cast_no_check (eq_refl (Some true)). Qed.
