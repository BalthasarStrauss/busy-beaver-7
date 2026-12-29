(* BSIM7_4150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112318324020901 ops=45589185 p=12 *)
Lemma bsim_4150_00 : halts (TM_from_str "1RB0LG_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45589201). vm_cast_no_check (eq_refl (Some true)). Qed.
