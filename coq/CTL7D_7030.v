(* CTL7D_7030.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7030) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG0RD_1LF0RE_1LD1RA_1LB0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG0LD_1RF0LE_1RD1LA_1RB0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_01 : ~halts (TM_from_str "1RB1RB_0LC1RC_0RE1LD_1LC1LG_1RA1RF_---0LB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LC_0LE1RD_1RC1RG_1LA1LF_---0RB_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_02 : ~halts (TM_from_str "1RB1RC_0LC0LA_1RB1RD_1RE0RF_1LE1LC_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RA_1LB1LD_1LE0LF_1RE1RC_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_---0RD_0RF1LE_1LD1RG_1RA1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_---0LD_0LF1RE_1RD1LG_1LA1RF_1LB0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_04 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RB0LD_0RE0LC_1RA1RF_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LB0RD_0LE0RC_1LA1LF_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_05 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_---0RE_---0RF_0RC0LG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_---0LE_---0LF_0LC0RG_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_06 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD0LD_0LA0RA_1LF0RG_0RA1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1LD0RD_0RA0LA_1RF0LG_0LA1RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_07 : ~halts (TM_from_str "1RB1RE_1RC1RC_0LD1RG_1RA1LD_0RF0LE_1LB---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_0RD1LG_1LA1RD_0LF0RE_1RB---_0LC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_08 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RD_0RG0LA_1LF---_1RA0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LD_0LG0RA_1RF---_1LA0RF_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_0RG1RE_0LE1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RB_0LG1LE_0RE1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0RE_1LE0LB_1LA0LE_0LC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD0LE_1RE0RB_1RA0RE_0RC0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_11 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0RG_0LE---_0LF1LE_0LG0RC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD0LG_0RE---_0RF1RE_0RG0LC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_12 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0RB_1LE0RF_1LC0LB_1RA---_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0LB_1RE0LF_1RC0RB_1LA---_0LD1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7030_13 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LD_1LE1RA_1RF1LF_0LB0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0RD_1RE1LA_1LF1RF_0RB0LC_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
