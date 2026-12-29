(* BSIM7_13664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82256601334 ops=22512885 p=12 *)
Lemma bsim_13664_00 : halts (TM_from_str "1RB1LE_1RC1RD_0RD1RF_1LA0LA_1LB0LB_---0RG_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22512901). vm_cast_no_check (eq_refl (Some true)). Qed.
