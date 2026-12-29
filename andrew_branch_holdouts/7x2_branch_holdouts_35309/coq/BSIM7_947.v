(* BSIM7_947.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125984506 ops=1632993 p=12 *)
Lemma bsim_947_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1RE1LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984483 ops=1632993 p=12 *)
Lemma bsim_947_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1RE1LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984479 ops=1632993 p=12 *)
Lemma bsim_947_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1RE1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.
