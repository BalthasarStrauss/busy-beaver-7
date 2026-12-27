(* BSIM7_9465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60479900038716 ops=42527510 p=12 *)
Lemma bsim_9465_00 : halts (TM_from_str "1RB0LB_1RC0LA_1RD1RF_0RE0RB_1LE1RB_0RG---_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42527526). vm_cast_no_check (eq_refl (Some true)). Qed.
