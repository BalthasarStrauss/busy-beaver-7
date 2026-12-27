(* BSIM7_8123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148491486356792 ops=35905934 p=10 *)
Lemma bsim_8123_00 : halts (TM_from_str "1RB1RF_0LC1LE_1LD1LC_0LE0RG_1RA0LB_0LD---_0RD1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35905950). vm_cast_no_check (eq_refl (Some true)). Qed.
