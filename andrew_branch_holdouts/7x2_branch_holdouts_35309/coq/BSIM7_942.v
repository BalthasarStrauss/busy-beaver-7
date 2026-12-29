(* BSIM7_942.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92345609447 ops=1632992 p=12 *)
Lemma bsim_942_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1LE1LC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984461 ops=1632992 p=12 *)
Lemma bsim_942_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1RE1LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984463 ops=1632992 p=12 *)
Lemma bsim_942_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1RE1LC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.
