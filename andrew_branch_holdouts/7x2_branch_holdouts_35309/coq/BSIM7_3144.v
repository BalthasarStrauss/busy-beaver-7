(* BSIM7_3144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11747753913679 ops=26175519 p=12 *)
Lemma bsim_3144_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RE0RC_0RA0RF_0RB---_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26175535). vm_cast_no_check (eq_refl (Some true)). Qed.
