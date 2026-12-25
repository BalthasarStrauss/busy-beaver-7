(* RRBA7_002.v — 5 machine-checked BB(7) RRBA proofs (shard 2) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_002_00 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_0RC0LE_0LD1LF_0LE1RG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_002_01 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LC1RD_1LE---_1RF1LE_0RG1RA_1LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_002_02 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LE0RD_1LE1LA_1LA1LG_0RD1RC_0LA---") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB1RB_0RC0LF_0RE0LD_1RE1RA_1RA1RG_0LD1LC_0RA---") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RE1 mir=True *)
Lemma rrba_002_03 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD0RA_1LE0LF_1LA1RB_1LC1RG_0RF---") c0.
Proof. apply (rrba72_loop2_mir _ (TM_from_str "1LB1RB_0LC0LF_0RD0LA_1RE0RF_1RA1LB_1RC1LG_0LF---") (0%nat, 16%nat) 1%nat 6%nat 40000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_002_04 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_---1RE_0LF1RB_1RF1LG_0LA1RA") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB1RB_1RC0LD_0RE1RA_---1LE_0RF1LB_1LF1RG_0RA1LA") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.
