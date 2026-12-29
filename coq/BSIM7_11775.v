(* BSIM7_11775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54227615321 ops=21681252 p=12 *)
Lemma bsim_11775_00 : halts (TM_from_str "1RB0LB_1LC0RD_---1LA_1RF1LE_1LD0RG_0LD0LC_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21681268). vm_cast_no_check (eq_refl (Some true)). Qed.
