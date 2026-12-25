(* RRBA7_000.v — 5 machine-checked BB(7) RRBA proofs (shard 0) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=True *)
Lemma rrba_000_00 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LG_1LE0LB_0RB0LC_0RG0RA_1LC1RF") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RG_1RE0RB_0LB0RC_0LG0LA_1RC1LF") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_000_01 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RD_1RE0LB_1RF1RC_0RG1LD_1RA1RB") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LD_1LE0RB_1LF1LC_0LG1RD_1LA1LB") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_000_02 : ~halts (TM_from_str "1RB---_1LC1LE_1RG0RD_0RC1LA_1LG0LF_0LE1LD_0LB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_000_03 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LG_0LE1LG_1LF0RA_0LA1LC_1RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_000_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LG1LD_1RE1LF_1LA1LE_1LD0RB_---1LB") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB0LB_0RC1LF_0RG1RD_1LE1RF_1RA1RE_1RD0LB_---1RB") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.
