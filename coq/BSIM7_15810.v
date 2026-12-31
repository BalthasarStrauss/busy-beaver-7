(* BSIM7_15810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8817072410467 ops=26883598 p=8 *)
Lemma bsim_15810_00 : halts (TM_from_str "1RB0RB_0LC0RB_0RD1LC_1RA0LE_1LF0LG_1LD0LA_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26883614). vm_cast_no_check (eq_refl (Some true)). Qed.
