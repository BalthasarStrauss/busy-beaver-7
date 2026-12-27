(* BSIM7_5545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13127869428996 ops=22844164 p=12 *)
Lemma bsim_5545_00 : halts (TM_from_str "1RB0RD_1RC---_0LA1LG_0LE0RD_1RF1LE_1RD1RG_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844180). vm_cast_no_check (eq_refl (Some true)). Qed.
