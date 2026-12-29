(* BSIM7_2217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9929959716072 ops=11121089 p=6 *)
Lemma bsim_2217_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1RB_1RE0RD_1RF0RB_0LB0LF_1LF0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 11121105). vm_cast_no_check (eq_refl (Some true)). Qed.
