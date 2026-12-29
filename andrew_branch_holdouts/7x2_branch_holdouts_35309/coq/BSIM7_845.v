(* BSIM7_845.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184679207207 ops=1547596 p=12 *)
Lemma bsim_845_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE1LG_1RF1LE_1RE0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273605 ops=1547596 p=12 *)
Lemma bsim_845_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE0LG_1RF1LE_1LE0LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273603 ops=1547596 p=12 *)
Lemma bsim_845_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE0LG_1RF1LE_1LE0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
