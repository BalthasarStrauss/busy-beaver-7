(* BSIM7_3081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=866245356778 ops=36851805 p=10 *)
Lemma bsim_3081_00 : halts (TM_from_str "1RB0RF_1LC0LA_0LD0LB_1RE1LG_0RA1LD_1RG---_1RC0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36851821). vm_cast_no_check (eq_refl (Some true)). Qed.
