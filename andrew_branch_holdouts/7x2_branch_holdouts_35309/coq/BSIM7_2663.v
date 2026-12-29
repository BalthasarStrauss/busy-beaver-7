(* BSIM7_2663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1310139904 ops=19124590 p=11 *)
Lemma bsim_2663_00 : ~ halts (TM_from_str "1RB1LE_1RC1LC_1LD0RC_0LA0RB_0LG1LF_0LD0LF_0RE---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 19124606). vm_cast_no_check (eq_refl (Some false)). Qed.
