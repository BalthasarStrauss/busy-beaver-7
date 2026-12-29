(* BSIM7_4628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046260 ops=54158028 p=12 *)
Lemma bsim_4628_00 : halts (TM_from_str "1RB1LG_1RC0RD_1RD---_1LE1RD_1LA0LF_0RE1LF_1LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158044). vm_cast_no_check (eq_refl (Some true)). Qed.
