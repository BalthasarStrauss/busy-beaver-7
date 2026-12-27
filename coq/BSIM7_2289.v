(* BSIM7_2289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79348899947632 ops=31936679 p=12 *)
Lemma bsim_2289_00 : halts (TM_from_str "1RB1LE_0RC1RC_1RD0RB_0LA1LF_0LD0LG_1LD0LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31936695). vm_cast_no_check (eq_refl (Some true)). Qed.
