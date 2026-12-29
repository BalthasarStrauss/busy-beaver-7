(* BSIM7_11673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719480214 ops=16777241 p=12 *)
Lemma bsim_11673_00 : halts (TM_from_str "1RB0LB_1LC1LF_1RD1LB_0LC0RE_0RC0RD_0LG1RC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16777257). vm_cast_no_check (eq_refl (Some true)). Qed.
