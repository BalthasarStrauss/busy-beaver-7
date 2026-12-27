(* BSIM7_9446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690051688726 ops=42456422 p=12 *)
Lemma bsim_9446_00 : halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1RE0RD_0RA0RF_1LA0RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42456438). vm_cast_no_check (eq_refl (Some true)). Qed.
