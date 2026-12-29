(* CTL7D_6210.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6210) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE1LG_1LF0LC_0LC1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_1RE1RG_1RF0RC_0RC1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE1RF_1LC---_1LG1LA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RF0RD_1RE1LF_1RC---_1RG1RA_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_02 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RE_0LF0LA_1LF0RC_1LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0LE_0RF0RA_1RF0LC_1RG0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_0RD1LA_1LE0RF_0LE1RA_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_0LD1RA_1RE0LF_0RE1LA_0LG0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_04 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_1LE0LD_0RA1LA_0LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_1RE0RD_0LA1RA_0RA0LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_05 : ~halts (TM_from_str "1RB0RD_0LC---_0RC1RD_1LE1RF_0LC1LF_1LG0RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0LC1LD_1RE1LF_0RC1RF_1RG0LD_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB1LE_1LF---_0RD0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB1RE_1RF---_0LD0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB1LE_1LF0RE_1LG1RE_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB1RE_1RF0LE_1RG1LE_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_08 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1LF_0RF0RE_0RB0LG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1RF_0LF0LE_0LB0RG_1RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_09 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LA---_1LG0RE_0RF0RB_0RD1LA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RA---_1RG0LE_0LF0LB_0LD1RA_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_10 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD---_0LD1RA_1LF1RA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD---_0RD1LA_1RF1LA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_11 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD---_0LD0RA_0RF0LB_0RC0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD---_0RD0LA_0LF0RB_0LC0RG_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_12 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LG0LD_1LE0RA_1RF1RB_---1RD_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RG0RD_1RE0LA_1LF1LB_---1LD_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RA1LE_1LF0LC_1LA1RG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1LA1RE_1RF0RC_1RA1LG_0RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LG0LD_1LE---_1LA1LG_1LG0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RG0RD_1RE---_1RA1RG_1RG0LA_1RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_15 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LE1LD_0RB1RD_1LF0LF_0RD1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RE1RD_0LB1LD_1RF0RF_0LD1RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_16 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1LD0LE_1LA0LD_0LG1RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD---_1RD0RE_1RA0RD_0RG1LA_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_17 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LC0RD_0RC0LE_1LE0LF_1RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RC0LD_0LC0RE_1RE0RF_1LA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_18 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RF_0LC0LE_1LA0LB_1LC0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LF_0RC0RE_1RA0RB_1RC0LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_0LD0LA_1RF0LG_0RC1RE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_0RD0RA_1LF0RG_0LC1LE_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_20 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_1LA0LF_1LB0RD_1RF1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1LE1RD_1RA0RF_1RB0LD_1LF1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_21 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD---_1RE1LE_1LF1LA_0LG0RG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD---_1LE1RE_1RF1RA_0RG0LG_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_22 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LF0LE_1LG0LD_0RA---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RF0RE_1RG0RD_0LA---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_23 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RG1LA_1LA1RE_0RA0LF_0RB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_1LG1RA_1RA1LE_0LA0RF_0LB1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6210_24 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD---_1LE0RG_1RA0LF_1LA1LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD---_1RE0LG_1LA0RF_1RA1RC_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
