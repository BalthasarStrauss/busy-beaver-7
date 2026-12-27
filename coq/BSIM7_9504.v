(* BSIM7_9504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74227288956329 ops=42598058 p=12 *)
Lemma bsim_9504_00 : halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_1RF1LE_1RB---_1LA1RG_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598074). vm_cast_no_check (eq_refl (Some true)). Qed.
