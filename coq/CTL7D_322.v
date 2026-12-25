(* CTL7D_322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RF_1RE0LA_1LB1RC_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LF_1LE0RA_1RB1LC_0RF0LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RA_1LE1LD_---0LF_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LA_1RE1RD_---0RF_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RA_1LE1LD_---0LF_1LG1LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LA_1RE1RD_---0RF_1RG1RF_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD1LE_0LC0RG_0LF1LC_0RA---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD1RE_0RC0LG_0RF1RC_0LA---_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD1LE_0LC0RG_0LF1LC_0RA---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD1RE_0RC0LG_0RF1RC_0LA---_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_05 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA1RF_---0LE_1LC1LD_1RG1RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA1LF_---0RE_1RC1RD_1LG1LB_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_06 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA1RG_---0LE_1LF1LD_0LA1LF_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA1LG_---0RE_1RF1RD_0RA1RF_1LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_07 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD1RA_1LE0LF_1RF1LE_1LG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD1LA_1RE0RF_1LF1RE_1RG0LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LD0LA_1LF1LE_0LG0LC_0RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_0RD0RA_1RF1RE_0RG0RC_0LB0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1RG_1RE1RA_1LF0LE_1LC0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_0LD1LG_1LE1LA_1RF0RE_1RC0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1RG_1RE1RA_1LF0LE_1LC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_0LD1LG_1LE1LA_1RF0RE_1RC1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0LE_0LC1RC_---0LF_0LG0RB_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0RE_0RC1LC_---0RF_0RG0LB_1LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RF_1RF0LE_1LB1RC_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LF_1LF0RE_1RB1LC_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LF0RE_1LD1RG_1LG1LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA---_1RF0LE_1RD1LG_1RG1RA_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RA_1RA1LA_0LF1RG_1LC0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA0LA_1LA1RA_0RF1LG_1RC0LF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RA_1RF1LA_0LF1RD_1RB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA0LA_1LF1RA_0RF1LD_1LB0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1RF_1LA1LE_0RA1LC_0RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RD1LF_1RA1RE_0LA1RC_0LG0LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1RF_1LA1LE_0RA1LC_1RG0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RD1LF_1RA1RE_0LA1RC_1LG0LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LF0RE_1LD1RG_1LG1LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA---_1RF0LE_1RD1LG_1RG1RA_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LA_1RG1LC_0LE0RF_1RB---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RA_1LG1RC_0RE0LF_1LB---_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LC_0RB0LE_1RF1LG_0RC1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RC_0LB0RE_1LF1RG_0LC1LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_21 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LC_0RG0LE_1RF1LD_0RC1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RC_0LG0RE_1LF1RD_0LC1LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LC_0RG0LE_1RF1LD_0RC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RC_0LG0RE_1LF1RD_0LC1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_322_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0LB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0RB---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
