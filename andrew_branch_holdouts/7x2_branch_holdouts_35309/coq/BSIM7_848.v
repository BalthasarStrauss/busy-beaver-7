(* BSIM7_848.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246238515843 ops=1547596 p=12 *)
Lemma bsim_848_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE1LG_1RF1LE_0RG0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=215459101761 ops=1547596 p=12 *)
Lemma bsim_848_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE1LG_1RF1LE_0RG0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273603 ops=1547596 p=12 *)
Lemma bsim_848_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE1LG_1RF1LE_1LE0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
