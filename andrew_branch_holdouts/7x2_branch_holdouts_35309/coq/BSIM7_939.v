(* BSIM7_939.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92345609441 ops=1632990 p=12 *)
Lemma bsim_939_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1LE1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984453 ops=1632990 p=12 *)
Lemma bsim_939_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1RE1LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984455 ops=1632990 p=12 *)
Lemma bsim_939_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1RE1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.
