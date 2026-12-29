(* BSIM7_3456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152678125324 ops=30682374 p=12 *)
Lemma bsim_3456_00 : halts (TM_from_str "1RB1LC_1LC0RG_1RD0LC_1RE1RF_0LA0LF_---0RG_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
