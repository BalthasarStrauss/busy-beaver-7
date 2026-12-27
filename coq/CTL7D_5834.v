(* CTL7D_5834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1LD_0RE1LB_0RF1RF_1LG1RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1RD_0LE1RB_0LF1LF_1RG1LE_0RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LE0RD_0RB1RD_1LF1LB_1LG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RE0LD_0LB1LD_1RF1RB_1RG0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD1LB_1RA0LE_1LF0RC_1LG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LD1RB_1LA0RE_1RF0LC_1RG0RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RE0LD_1RA0LG_1LB0RF_0RD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LE0RD_1LA0RG_1RB0LF_0LD1LF_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_04 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LE1RD_0RA0LB_1RC1LD_0LC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RE1LD_0LA0RB_1LC1RD_0RC0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RB0RC_0LF0RG_0LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD0RB_1LB0LC_0RF0LG_0RG0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LA0LD_1LE0RE_1RF1LG_1RB1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RA0RD_1RE0LE_1LF1RG_1LB1RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5834_07 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE0LD_0RB0LC_0RA0LG_1RB1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE0RD_0LB0RC_0LA0RG_1LB1LF_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5834_08 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE0LD_0RB0LC_0RF0LG_1RB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE0RD_0LB0RC_0LF0RG_1LB1LF_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LE1LD_1LB0LD_0RB---_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RE1RD_1RB0RD_0LB---_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_10 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RD0LB_---0RE_1RA1RG_1LB0LG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0LD0RB_---0LE_1LA1LG_1RB0RG_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_11 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE1LD_1LB0LD_0RA---_0RD1RF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE1RD_1RB0RD_0LA---_0LD1LF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LD_1LE1LG_1LF1RB_1LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RD_1RE1RG_1RF1LB_1RA0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1LA1LE_1LF0LC_1LA0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1RA1RE_1RF0RC_1RA0LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RE0LD_0LE0LC_1RA0RF_0RG1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LE0RD_0RE0RC_1LA0LF_0LG1RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0RE0LF_---0RB_1RA0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0LE0RF_---0LB_1LA0RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_16 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LB_1LA1LD_---1RA_0RA1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1RB_1RA1RD_---1LA_0LA1LG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_17 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_0RA---_0RB1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_1RE1RG_0LA---_0LB1RA_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_18 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RF_1LE1LD_1RE1LC_1LG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0RB1LF_1RE1RD_1LE1RC_1RG1LA_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_19 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0LC_1LB0RG_0RA1LC_1RC1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0RC_1RB0LG_0LA1RC_1LC1LA_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_20 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_1RE0RF_1LE0LB_1LF0RA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_1LE0LF_1RE0RB_1RF0LA_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_21 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1LD_1LE1LD_1LF1RE_0RA0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RF1RD_1RE1RD_1RF1LE_0LA0RC_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_22 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RA1RD_1LE1RC_0LA1LF_0RC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LA1LD_1RE1LC_0RA1RF_0LC0RE_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_23 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_1LF0RB_1LE0RA_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_1RF0LB_1RE0LA_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5834_24 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LF0LD_1LA0LF_1LB0RF_1RD1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RF0RD_1RA0RF_1RB0LF_1LD1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
