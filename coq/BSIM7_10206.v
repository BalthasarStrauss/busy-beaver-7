(* BSIM7_10206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286510179605 ops=43740792 p=12 *)
Lemma bsim_10206_00 : halts (TM_from_str "1RB1RC_0RC0RB_1LD1RB_1LE1LG_0LA0LF_0RC1LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
