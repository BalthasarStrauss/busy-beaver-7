(* BSIM7_9502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74227288956329 ops=42598058 p=12 *)
Lemma bsim_9502_00 : halts (TM_from_str "1RB---_1LC0RC_1RE1LD_1RB0LD_1LD1RF_0RG0RE_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598074). vm_cast_no_check (eq_refl (Some true)). Qed.
