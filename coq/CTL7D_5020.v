(* CTL7D_5020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5020) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0RC1LA_1RF0LA_1RB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0LC1RA_1LF0RA_1LB---_0RD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1RE0LG_1LA0RF_1LE0RB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1LE0RG_1RA0LF_1RE0LB_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_02 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RB_0RF0LE_1LG1RF_1LF0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LB_0LF0RE_1RG1LF_1RF0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_03 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD0RG_1LE1LD_1RF0LB_1RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RD0LG_1RE1RD_1LF0RB_1LA0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RG_1LF1LA_1LD0LF_1RC0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LG_1RF1RA_1RD0RF_1LC0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LB_1LE1LE_1LA0LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0RB_1RE1RE_1RA0RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RG0LA_1RF1LA_1RD---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1LG0RA_1LF1RA_1LD---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LC_---1LA_1LA1LC_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RC_---1RA_1RA1RC_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RC_1LA1RG_1LA0LC_0RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LC_1RA1LG_1RA0RC_0LB0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1RA1LD_1RC1LE_1RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_1LA1RD_1LC1RE_1LA0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_0LG1RA_1LA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_0RG1LA_1RA0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_0LG1RA_1LA0RE_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_0RG1LA_1RA0LE_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LA1RD_1RE---_1LF1RG_1LA0LA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RA1LD_1LE---_1RF1LG_1RA0RA_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RE1RD_1RE---_1LF1RG_1LA0LA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0LE1LD_1LE---_1RF1LG_1RA0RA_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RG1RE_1LC0RA_0LC1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LG1LE_1RC0LA_0RC1RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_15 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RA0LD_1LA1LB_1LF0RG_1LD---_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LA0RD_1RA1RB_1RF0LG_1RD---_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_17 : ~halts (TM_from_str "1RB0LF_0LC0RF_0LE1LD_1LE1LC_1RF0RA_0RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LF_0RE1RD_1RE1RC_1LF0LA_0LG1LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_18 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RA1LD_1LE1LG_1LF0LD_1RC---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_0LA1RD_1RE1RG_1RF0RD_1LC---_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_19 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_1RE---_1RA0RF_0RG0LF_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_1LE---_1LA0LF_0LG0RF_0RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_20 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LD1LC_1RE0LE_1RA1LG_---0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0RD1RC_1LE0RE_1LA1RG_---0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_21 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LD1LC_1RE0LE_1RA1LG_0RC0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0RD1RC_1LE0RE_1LA1RG_0LC0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_22 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LE0RD_0RB1LC_1LD0RC_0LG1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_1RE0LD_0LB1RC_1RD0LC_0RG1RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_23 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LB1RC_0RC1LE_---1LA_1LG1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RB1LC_0LC1RE_---1RA_1RG1RA_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5020_24 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RA_1LE1LG_1LA0LB_1LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LA_1RE1RG_1RA0RB_1RC1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
