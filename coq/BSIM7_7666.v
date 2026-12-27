(* BSIM7_7666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33635181538305 ops=27250349 p=8 *)
Lemma bsim_7666_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_1RF1LE_1RD1LB_1RA0RF_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27250365). vm_cast_no_check (eq_refl (Some true)). Qed.
