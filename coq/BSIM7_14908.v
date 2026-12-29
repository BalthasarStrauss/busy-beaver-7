(* BSIM7_14908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54130631325 ops=26147774 p=12 *)
Lemma bsim_14908_00 : halts (TM_from_str "1RB0RG_1LC0RD_1RE1LA_---0RC_1LF1RC_0LA1LF_0LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147790). vm_cast_no_check (eq_refl (Some true)). Qed.
