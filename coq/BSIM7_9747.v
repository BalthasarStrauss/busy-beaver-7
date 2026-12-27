(* BSIM7_9747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71414793731361 ops=42779696 p=12 *)
Lemma bsim_9747_00 : halts (TM_from_str "1RB0RA_0LC1RA_0LF1LD_1RE1LC_---1RF_1RC1LG_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42779712). vm_cast_no_check (eq_refl (Some true)). Qed.
