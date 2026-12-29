(* BSIM7_4619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046261 ops=54158028 p=12 *)
Lemma bsim_4619_00 : halts (TM_from_str "1RB---_1RC1LG_1LD0RD_1LE1RD_1LB0LF_0RE1LF_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158044). vm_cast_no_check (eq_refl (Some true)). Qed.
