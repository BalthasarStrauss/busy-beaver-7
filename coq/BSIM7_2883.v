(* BSIM7_2883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40258416743199 ops=35954185 p=9 *)
Lemma bsim_2883_00 : halts (TM_from_str "1RB0RG_1RC0RF_1LD0RD_0RE0LE_1LC1RF_0RB0RA_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35954201). vm_cast_no_check (eq_refl (Some true)). Qed.
