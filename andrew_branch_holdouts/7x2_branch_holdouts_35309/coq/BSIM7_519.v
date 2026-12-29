(* BSIM7_519.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40913129492 ops=996758 p=12 *)
Lemma bsim_519_00 : halts (TM_from_str "1RB---_1LC0RB_0LF1LD_1LE0LE_1LB0LC_1RA0LG_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 996774). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37281526863 ops=1000080 p=12 *)
Lemma bsim_519_01 : halts (TM_from_str "1RB1LE_0RC0RB_0LD1RB_1RE1RA_1LF0LG_0LA1LE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1000096). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37281221569 ops=1000080 p=12 *)
Lemma bsim_519_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1RC_1LG0LF_1LC---_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1000096). vm_cast_no_check (eq_refl (Some true)). Qed.
