(* RRBA7_025.v — 5 machine-checked BB(7) RRBA proofs (shard 25) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_025_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LD1LD_1RE0LD_1RF1LE_1LE1RG_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_025_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF0RA_1RC1LD_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_025_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LG0RD_0RB0RE_1RF0LB_0RD0RC_1LD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_025_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF1RG_1LF1RG_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_025_04 : ~halts (TM_from_str "1RB---_1LC1RC_0LE1RD_0RF1LE_1LD0RD_1RA0RG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
