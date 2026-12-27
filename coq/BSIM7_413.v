(* BSIM7_413.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67725446627 ops=28293729 p=12 *)
Lemma bsim_413_01 : halts (TM_from_str "1RB1RD_1LC1RA_0RA0LD_0RE1RG_0LB0RF_1RE1RC_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28293745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102269645656 ops=40971401 p=12 *)
Lemma bsim_413_02 : halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1LD_0LF1LC_0LB0LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40971417). vm_cast_no_check (eq_refl (Some true)). Qed.
