(* RRBA7_122.v — 5 machine-checked BB(7) RRBA proofs (shard 122) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_122_00 : ~halts (TM_from_str "1RB0RC_0LB1LC_1LD1RF_1LE1LG_0RF---_0RA1RC_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_122_01 : ~halts (TM_from_str "1RB0RC_0LC1LD_1LB0RD_0LE1LF_1RF---_1RG0RA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_122_02 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RF1LD_0RB0LB_1LD0RA_0RG---_1LA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_122_03 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RF_1LE0LA_0LA1LC_0RD0RG_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_122_04 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD1RB_1LE---_1LF1LA_0LG1RC_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
