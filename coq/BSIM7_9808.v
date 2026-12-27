(* BSIM7_9808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512335849069 ops=42998475 p=12 *)
Lemma bsim_9808_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RB1RE_0LB0LG_1LE---_0LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42998491). vm_cast_no_check (eq_refl (Some true)). Qed.
