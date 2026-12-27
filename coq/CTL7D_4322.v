(* CTL7D_4322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_00 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RD1LA_0RG1RE_1RF1LA_0RD0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LD1RA_0LG1LE_1LF1RA_0LD0RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_01 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RD1LA_1RG1RE_1RF1LA_0RD0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LD1RA_1LG1LE_1LF1RA_0LD0RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA1LD_1LB1LG_1RF1LE_0RA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LA1RD_1RB1RG_1LF1RE_0LA0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4322_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0LC_1RE1LG_---1RF_0RB1LA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0RC_1LE1RG_---1LF_0LB1RA_1RD1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_04 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RB0LD_1LA1RC_0LC1LF_1LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LB0RD_1RA1LC_0RC1RF_1RG0LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LC_0RB1RA_0LF1LE_0LG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LB1RC_0LB1LA_0RF1RE_0RG0RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RD0RA_1LC1LE_1RG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RD0RC_1LD0LA_1RC1RE_1LG1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_---1RD_1LE1RD_1LF1LA_0RB0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_---1LD_1RE1LD_1RF1RA_0LB0RG_0LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4322_08 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0LC_1RG1RA_1LA0LF_1LC0RD_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0RC_1LG1LA_1RA0RF_1RC0LD_1LE1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_09 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RG_1RB1LE_1RF1LD_0LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1LG_1LB1RE_1LF1RD_0RD0LA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1LC0RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1RC0LG_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RF1LA_1RD0LD_0LG0RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LF1RA_1LD0RD_0RG0LB_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_12 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RC_0LF0RE_---0RF_1LF0LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LC_0RF0LE_---0LF_1RF0RG_1LB1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RB_0RG0LE_1LF1RF_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LB_0LG0RE_1RF1LF_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_14 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD1RG_0RA1LD_1RF0LB_1LB0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RD1LG_0LA1RD_1LF0RB_1RB0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_15 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RB_---1LA_1LB1RG_0LE1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LB_---1RA_1RB1LG_0RE1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_16 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1LB_1RE0RG_1LF0RA_1LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD1RB_1LE0LG_1RF0LA_1RC1RF_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LE1LE_1LA0LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1RE1RE_1RA0RD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LE1LE_1LA0LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1RE1RE_1RA0RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LA_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RC_---1LA_1LF1LA_0RB1LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LC_---1RA_1RF1RA_0LB1RG_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_1LA0LE_0LD0RF_1RD---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_1RA0RE_0RD0LF_1LD---_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_22 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_0LG1RA_0RE0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_0RG1LA_0LE0RE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_23 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RD1LC_1RA1LE_---0RB_0LG0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_1LD1RC_1LA1RE_---0LB_0RG0LG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4322_24 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA1LF_---0RG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA1RF_---0LG_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
