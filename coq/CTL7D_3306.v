(* CTL7D_3306.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3306) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_0LE1LD_0LF0LC_1RF1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_0RE1RD_0RF0RC_1LF1RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_01 : ~halts (TM_from_str "1RB0LG_1LC0RG_---1RD_1LE1LD_1LF0LB_0RA0LD_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_---1LD_1RE1RD_1RF0RB_0LA0RD_1LF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_02 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD1LC_0LB1RE_0RC1LF_---0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD1RC_0RB1LE_0LC1RF_---0RA_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_03 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_1LA0RE_1LF1LA_1LD1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_1RA0LE_1RF1RA_1RD1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_04 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD1LD_1RE1LF_0RB1RE_0LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LD1RD_1LE1RF_0LB1LE_0RA0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1LA1LG_1RC0RF_---0RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1RA1RG_1LC0LF_---0LB_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3306_06 : ~halts (TM_from_str "1RB0LG_1LC1RG_---1LD_0RD0LE_0LF0LC_1LA1RB_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_---1RD_0LD0RE_0RF0RC_1RA1LB_1LG1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_07 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE0RG_1LB0LB_1RC---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LF_1RE0LG_1RB0RB_1LC---_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_08 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RB_1LE1RC_1LF0LE_0LA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD0LB_1RE1LC_1RF0RE_0RA1RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RD_0RF1LE_---0LD_1LA1LB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LD_0LF1RE_---0RD_1RA1RB_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RB_1RE---_0LF1LE_0RA1LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LB_1LE---_0RF1RE_0LA1RA_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD---_1RG1LB_1RB0RF_1LC0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD---_1LG1RB_1LB0LF_1RC0RG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LC_1LF1LE_0LF1LD_0RB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RC_1RF1RE_0RF1RD_0LB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_13 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---0LE_1RE1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---0RE_1LE1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_14 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0RG1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0LG1RE_---1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_0RE---_1LA0RA_1LC0LC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD1RA_0LE---_1RA0LA_1RC0RC_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RA_1LA0LE_---0LC_1RB1RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LA_1RA0RE_---0RC_1LB1LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3306_18 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LE0LE_1LB0RF_0RA---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LB_1RE0RE_1RB0LF_0LA---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_19 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_1RD---_1LF1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_1LD---_1RF1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3306_20 : ~halts (TM_from_str "1RB0RA_0LC1LB_0LE1LD_1RD0RE_1RA1LF_0LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_0RE1RD_1LD0LE_1LA1RF_0RA0RG_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_21 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_1LE0LD_1LF0LC_1RB---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1LD_1RE0RD_1RF0RC_1LB---_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_22 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LE_1RE---_1LF1LC_1LA1RE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_0RD0RE_1LE---_1RF1RC_1RA1LE_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_23 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RD_0LE0RC_1RF0LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LD_0RE0LC_1LF0RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3306_24 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RE0RC_0RA---_1LG1LB_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LE0LC_0LA---_1RG1RB_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
