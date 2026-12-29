(* CTL7D_021.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 21) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_00 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD---_1LE0LE_1RF1LD_1RD1LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_0RD---_1RE0RE_1LF1RD_1LD1RG_1LA0LF") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD---_1LE0LE_1RF1LD_1RD1LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0RD---_1RE0RE_1LF1RD_1LD1RG_1LA0LF") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_02 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_0RA1LD_0LE1LG_1LB1LF_1RG1LE_---0RC") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_03 : ~halts (TM_from_str "1RB1LD_1LC0LC_0RA1LB_1RE0RA_1RF0RD_1RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_0LA1RB_1LE0LA_1LF0LD_1LG0LB_0RB---") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_04 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RA1LB_1RE0RA_1RF0RD_0RG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LA1RB_1LE0LA_1LF0LD_0LG0RA_0RB---") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_05 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1RA0RA_0LC1LF_0LG0LC_---0LD") (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD1LE_1LB1RD_0LA0LG_1RB1LA_---0RE") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_0RE1LD_---1LA_0RA0RC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD1LF_0LE1RD_---1RA_0LA0LC_1RB1LA") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA0RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD1LF_1LE1RD_---0RC_0LA0LE_1RE1LA") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=True *)
Lemma ctld_021_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RF_1RE1LD_---0LC_0RA0RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD1LF_1LE1RD_---0RC_0LA0LE_1RE1LA") (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
