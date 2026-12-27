(* BSIM7_9565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34407241134206 ops=42669285 p=12 *)
Lemma bsim_9565_00 : halts (TM_from_str "1RB0RE_1RC1LA_0RD0RF_1RE0RG_1LF0LE_1RC0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42669301). vm_cast_no_check (eq_refl (Some true)). Qed.
