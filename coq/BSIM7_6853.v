(* BSIM7_6853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35883543814578 ops=27560197 p=10 *)
Lemma bsim_6853_00 : halts (TM_from_str "1RB1RF_1RC0RG_1LD0LC_0RF0LE_0RB1LC_0RA1RF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27560213). vm_cast_no_check (eq_refl (Some true)). Qed.
