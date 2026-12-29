(* BSIM7_6231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11725759478 ops=105426617 p=11 *)
Lemma bsim_6231_00 : halts (TM_from_str "1RB1LG_1LC0LB_1RE0RD_1RG1LB_1LB1RF_1RC0RE_1RA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 105426633). vm_cast_no_check (eq_refl (Some true)). Qed.
