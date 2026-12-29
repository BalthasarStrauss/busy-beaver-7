(* BSIM7_858.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184679847813 ops=1547596 p=12 *)
Lemma bsim_858_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---1LD_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900433733 ops=1547596 p=12 *)
Lemma bsim_858_01 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---1LD_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=246238675973 ops=1547596 p=12 *)
Lemma bsim_858_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---1LD_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
