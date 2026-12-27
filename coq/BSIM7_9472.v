(* BSIM7_9472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183616867340069 ops=42560003 p=11 *)
Lemma bsim_9472_00 : halts (TM_from_str "1RB0LA_1RC1LB_0RD0RF_0LD1RE_1LA---_0RG1RG_1RA1RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 42560019). vm_cast_no_check (eq_refl (Some true)). Qed.
