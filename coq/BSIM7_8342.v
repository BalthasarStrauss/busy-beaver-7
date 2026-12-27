(* BSIM7_8342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82345398181689 ops=39144277 p=7 *)
Lemma bsim_8342_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE---_1LC1RF_0RG1RF_0RA1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39144293). vm_cast_no_check (eq_refl (Some true)). Qed.
