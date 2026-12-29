(* BSIM7_15058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77203924315 ops=24347247 p=12 *)
Lemma bsim_15058_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_1RE1LE_0LC0RA_0LA1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24347263). vm_cast_no_check (eq_refl (Some true)). Qed.
