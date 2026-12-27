(* BSIM7_11413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136991373701645 ops=47302263 p=9 *)
Lemma bsim_11413_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LB1LE_0RG1RB_0LF0LA_1RB1RC_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47302279). vm_cast_no_check (eq_refl (Some true)). Qed.
