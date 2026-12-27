(* BSIM7_2968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75005815750 ops=25640396 p=10 *)
Lemma bsim_2968_00 : halts (TM_from_str "1RB0LA_0LC0RF_1LD1LB_1LE0LA_1RC0RB_---1RG_1RE0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25640412). vm_cast_no_check (eq_refl (Some true)). Qed.
