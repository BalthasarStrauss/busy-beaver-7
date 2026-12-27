(* BSIM7_1949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55862226090 ops=28174406 p=12 *)
Lemma bsim_1949_00 : halts (TM_from_str "1RB1LA_0LC0RC_1RD1LB_1RE1RC_0LA1RF_0RB0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28174422). vm_cast_no_check (eq_refl (Some true)). Qed.
