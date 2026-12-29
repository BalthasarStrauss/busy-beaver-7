(* BSIM7_14561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35883478194563 ops=25372839 p=10 *)
Lemma bsim_14561_00 : halts (TM_from_str "1RB0RG_1LC0LB_0RE0LD_0RA1LB_1RA1RF_0RE1RF_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25372855). vm_cast_no_check (eq_refl (Some true)). Qed.
