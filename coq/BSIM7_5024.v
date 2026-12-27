(* BSIM7_5024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74457266846 ops=28174406 p=12 *)
Lemma bsim_5024_00 : halts (TM_from_str "1RB1LA_0LC0RC_1RD1LB_1RE1LF_0LA1RF_0RB1RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28174422). vm_cast_no_check (eq_refl (Some true)). Qed.
