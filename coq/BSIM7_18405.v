(* BSIM7_18405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86997458471011 ops=23204170 p=12 *)
Lemma bsim_18405_00 : halts (TM_from_str "1RB1LG_1LC1RE_1LD0LB_0RB1LF_1RC0RC_---0LA_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23204186). vm_cast_no_check (eq_refl (Some true)). Qed.
