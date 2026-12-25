(* BSIM7_1390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51121530061150 ops=23229784 p=12 *)
Lemma bsim_1390_00 : halts (TM_from_str "1RB0LC_0LC1RD_1RF1LA_1LE0RD_0RB0LB_0RG---_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23229800). vm_cast_no_check (eq_refl (Some true)). Qed.
