(* BSIM7_16702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68961622969689 ops=22835295 p=12 *)
Lemma bsim_16702_00 : halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0LA0LA_1LC0LF_0LG0RD_0RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22835311). vm_cast_no_check (eq_refl (Some true)). Qed.
