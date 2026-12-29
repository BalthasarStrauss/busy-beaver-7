(* BSIM7_4623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046261 ops=54158028 p=12 *)
Lemma bsim_4623_00 : halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1LE1RD_1LA0LF_0RE1LF_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158044). vm_cast_no_check (eq_refl (Some true)). Qed.
