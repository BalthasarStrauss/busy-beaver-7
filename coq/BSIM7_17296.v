(* BSIM7_17296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88156313288671 ops=24284390 p=12 *)
Lemma bsim_17296_00 : halts (TM_from_str "1RB0LA_1RC1LA_1RD1RF_1LB1LE_0LG0LC_1LD0RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24284406). vm_cast_no_check (eq_refl (Some true)). Qed.
