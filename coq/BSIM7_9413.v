(* BSIM7_9413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45225485496834 ops=42283573 p=12 *)
Lemma bsim_9413_00 : halts (TM_from_str "1RB0LC_1LC1RC_1LG1RD_1LA1LE_---0LF_0LB1LE_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42283589). vm_cast_no_check (eq_refl (Some true)). Qed.
