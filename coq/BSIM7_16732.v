(* BSIM7_16732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155865690778803 ops=21393007 p=12 *)
Lemma bsim_16732_00 : halts (TM_from_str "1RB1LG_1LC0RF_0RE1LD_0LC0LA_1LB1RE_---1RC_0RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21393023). vm_cast_no_check (eq_refl (Some true)). Qed.
