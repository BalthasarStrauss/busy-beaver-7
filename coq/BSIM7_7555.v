(* BSIM7_7555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55647288029 ops=24320301 p=12 *)
Lemma bsim_7555_00 : halts (TM_from_str "1RB1LA_1RC1RD_1LD0RG_0LA1RE_0RF0RC_---1RA_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24320317). vm_cast_no_check (eq_refl (Some true)). Qed.
