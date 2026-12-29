(* BSIM7_810.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123121660271 ops=1547596 p=12 *)
Lemma bsim_810_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_0LF0LC_1LA0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121660275 ops=1547596 p=12 *)
Lemma bsim_810_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_0LF0LC_1LA0RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121660281 ops=1547596 p=12 *)
Lemma bsim_810_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_0LF0LC_1LA0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
