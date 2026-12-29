(* BSIM7_839.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900433735 ops=1547596 p=12 *)
Lemma bsim_839_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE1LG_1RF0RA_1LE0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=215458621285 ops=1547596 p=12 *)
Lemma bsim_839_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE1LG_1RF1LE_0RG0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679207203 ops=1547596 p=12 *)
Lemma bsim_839_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE1LG_1RF1LE_0RG0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
