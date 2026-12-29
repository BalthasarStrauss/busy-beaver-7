(* BSIM7_12283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301637382695 ops=24826835 p=12 *)
Lemma bsim_12283_00 : halts (TM_from_str "1RB0RA_1RC0LE_0RD0LG_1RE1LG_1LB1RF_0LB---_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
