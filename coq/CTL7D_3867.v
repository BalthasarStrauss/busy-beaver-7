(* CTL7D_3867.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3867) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_00 : ~halts (TM_from_str "1RB0RC_0LC---_1LE0LD_0RC0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RE0RD_0LC0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_01 : ~halts (TM_from_str "1RB0RC_0LC---_1LF1RD_1RE1LF_1LC1RA_0LG1LD_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RF1LD_1LE1RF_1RC1LA_0RG1RD_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_02 : ~halts (TM_from_str "1RB0RC_0LC0RB_0RF1LD_0LE0RE_1LC0LF_0RA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LB_0LF1RD_0RE0LE_1RC0RF_0LA0RG_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_03 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RG1LA_1LE1RA_1LF1RB_0RD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1LG1RA_1RE1LA_1RF1LB_0LD0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3867_04 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LF1LD_0LE---_0RF0LF_1LA0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RF1RD_0RE---_0LF0RF_1RA0RC_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_05 : ~halts (TM_from_str "1RB0RC_0LC1LD_1RA1LB_1LF0RE_0RG1RD_1LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RD_1LA1RB_1RF0LE_0LG1LD_1RB0RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_06 : ~halts (TM_from_str "1RB0RC_0LC1RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_07 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA0LD_1LC0RE_1LB---_0RG1RA_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA0RD_1RC0LE_1RB---_0LG1LA_0RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_08 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA1LD_0LE1LC_1LA1LD_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA1RD_0RE1RC_1RA1RD_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_09 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LE0LD_1RE0RA_0RF0LC_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1RE0RD_1LE0LA_0LF0RC_1RC1LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_10 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RA1LD_1RD0LE_1LF1LC_0LC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1LA1RD_1LD0RE_1RF1RC_0RC0RF_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_11 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RG_1LE0LC_1LA0RD_---1RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_1RD0LG_1RE0RC_1RA0LD_---1LA_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_12 : ~halts (TM_from_str "1RB0RC_0RC0RF_1RD1RG_0LE0RA_1LC0LF_1LE1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1LD1LG_0RE0LA_1RC0RF_1RE1RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_13 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_1RE1LG_1LB0LA_0LC0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_1LE1RG_1RB0RA_0RC0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_14 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LD_1RE1LG_1LF0LA_---1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD0RD_1LE1RG_1RF0RA_---1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_15 : ~halts (TM_from_str "1RB0RC_0RC1RC_1RD0LC_1LE0RA_---0LF_1LA1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1LD0RC_1RE0LA_---0RF_1RA1RG_1RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_16 : ~halts (TM_from_str "1RB0RC_1LA0LA_1RD1LC_1RG1LE_---0LF_1RA0LD_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RA_1LD1RC_1LG1RE_---0RF_1LA0RD_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_17 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RF0LD_1LE1LG_1LF1LD_1RB0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1LF0RD_1RE1RG_1RF1RD_1LB0LD_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_18 : ~halts (TM_from_str "1RB0RC_1LA1RF_---1LD_1LE0LD_1RB0LG_0RB1RE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_---1RD_1RE0RD_1LB0RG_0LB1LE_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_19 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RC_1LE1LG_1LF0LD_0RC1LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LC_1RE1RG_1RF0RD_0LC1RE_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_20 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RG0LD_1RD1LE_0RB1RF_1RA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LG0RD_1LD1RE_0LB1LF_1LA1RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_21 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD0LB_1RF1RE_0LA0RG_0LE---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD0RB_1LF1LE_0RA0LG_0RE---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_22 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_1LG1LB_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_1RG1RB_1RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3867_23 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0RD_1RG0LB_0RF1LE_0LD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0LD_1LG0RB_0LF1RE_0RD1RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3867_24 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RD1LD_1LE0RE_1RF1RG_---0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LD1RD_1RE0LE_1LF1LG_---0RG_0RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
