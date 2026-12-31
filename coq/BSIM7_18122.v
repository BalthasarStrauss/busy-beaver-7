(* BSIM7_18122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97172427559000 ops=21296233 p=12 *)
Lemma bsim_18122_00 : halts (TM_from_str "1RB0LA_1RC1RF_1RD1RA_0RE1LB_1LF1RG_1LA0RF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21296249). vm_cast_no_check (eq_refl (Some true)). Qed.
