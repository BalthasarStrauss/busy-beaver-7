(* RRBA7_805.v — 5 machine-checked BB(7) RRBA proofs (shard 805) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_805_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1RG_1RA0RC_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_805_01 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RA_1LE1RA_1RF0LE_1LC1RG_1RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_805_02 : ~halts (TM_from_str "1RB---_1LC1LE_1LE0LD_1LC0LC_0RE0RF_1RG1RF_1RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_805_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_0LE1RD_1LF1RA_0LG1LA_0RG0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_805_04 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD1RG_0LE1LD_1RF1LC_0RB0RF_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
