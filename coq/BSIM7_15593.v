(* BSIM7_15593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137040899764 ops=26513121 p=12 *)
Lemma bsim_15593_00 : halts (TM_from_str "1RB1RF_1RC1RB_0LD0RD_1LG1LE_0LC0RA_1LD1RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26513137). vm_cast_no_check (eq_refl (Some true)). Qed.
