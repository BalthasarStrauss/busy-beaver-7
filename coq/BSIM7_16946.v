(* BSIM7_16946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57594868267283 ops=23400578 p=12 *)
Lemma bsim_16946_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1LA_1LE1LC_0LG1LF_0RC0LF_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23400594). vm_cast_no_check (eq_refl (Some true)). Qed.
