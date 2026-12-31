(* BSIM7_16020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11427856275809 ops=26078287 p=12 *)
Lemma bsim_16020_00 : halts (TM_from_str "1RB1LD_1RC1LE_1LA1RF_1LB1LA_---0LA_1LG0RG_1RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26078303). vm_cast_no_check (eq_refl (Some true)). Qed.
