(* BSIM7_080.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 80) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11190931987 ops=379905 p=12 *)
Lemma bsim_080_00 : halts (TM_from_str "1RB1LB_1LC0RD_0LA0LD_0LE1RF_1RA0LG_0RE---_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 379921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11190931977 ops=379905 p=12 *)
Lemma bsim_080_01 : halts (TM_from_str "1RB1LB_1LC0RD_0LF0LD_0LE1RF_1RA0LG_0RE---_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 379921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11190931973 ops=379905 p=12 *)
Lemma bsim_080_02 : halts (TM_from_str "1RB1LB_1LC0RD_0RD0LD_0LE1RF_1RA0LG_0RE---_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 379921). vm_cast_no_check (eq_refl (Some true)). Qed.
