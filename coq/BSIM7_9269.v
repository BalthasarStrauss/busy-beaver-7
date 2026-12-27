(* BSIM7_9269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4078158900360 ops=41575029 p=5 *)
Lemma bsim_9269_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD1LG_0LF1LE_1LD0LD_1LB0LA_---1RB") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 41575045). vm_cast_no_check (eq_refl (Some true)). Qed.
