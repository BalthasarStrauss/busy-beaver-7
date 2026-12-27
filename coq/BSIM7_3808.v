(* BSIM7_3808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16554608011610 ops=24512745 p=12 *)
Lemma bsim_3808_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1LA_0RA1RF_0RG---_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24512761). vm_cast_no_check (eq_refl (Some true)). Qed.
