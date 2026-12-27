(* BSIM7_9272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3171908888575 ops=41575029 p=5 *)
Lemma bsim_9272_00 : halts (TM_from_str "1RB1LG_1RC0RB_0LD0RB_0LF1LE_1LD0LD_1LB0LA_1RD---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 41575045). vm_cast_no_check (eq_refl (Some true)). Qed.
