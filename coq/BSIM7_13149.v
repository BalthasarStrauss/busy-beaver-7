(* BSIM7_13149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64808098309998 ops=24274086 p=7 *)
Lemma bsim_13149_00 : halts (TM_from_str "1RB---_1RC0LE_1RD1RF_1LB0LC_1LD1LF_0LG0RG_0LA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24274102). vm_cast_no_check (eq_refl (Some true)). Qed.
