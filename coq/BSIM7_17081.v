(* BSIM7_17081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668928025 ops=23029722 p=12 *)
Lemma bsim_17081_00 : halts (TM_from_str "1RB1LF_1RC1RD_1LB0RB_1RE1LD_---1RF_0RG0LA_1LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029738). vm_cast_no_check (eq_refl (Some true)). Qed.
