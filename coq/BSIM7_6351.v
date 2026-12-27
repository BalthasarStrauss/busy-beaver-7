(* BSIM7_6351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100079932067541 ops=35231362 p=12 *)
Lemma bsim_6351_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_0RE---_0LB1LF_1RE1RG_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231378). vm_cast_no_check (eq_refl (Some true)). Qed.
