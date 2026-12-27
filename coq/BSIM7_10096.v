(* BSIM7_10096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72135515675582 ops=25560035 p=12 *)
Lemma bsim_10096_00 : halts (TM_from_str "1RB1RD_1RC1RF_1LD1RG_1LE0LD_0RA1LA_0RB1RE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25560051). vm_cast_no_check (eq_refl (Some true)). Qed.
