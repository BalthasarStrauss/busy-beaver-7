(* CTL7D_3314.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3314) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3314_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD---_1LE1LF_1RA0LD_1LD0LE_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD---_1RE1RF_1LA0RD_1RD0RE_1LE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_01 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD1LF_1LE1RG_1LF0LG_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD1RF_1RE1LG_1RF0RG_1LA0RE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_02 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_0RE0LD_1RC1RA_1RG1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_0LE0RD_1LC1LA_1LG1LF_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_03 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RF0LD_0LE0RG_1LB---_1RA0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LF0RD_0RE0LG_1RB---_1LA0LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3314_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA1RC_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA1LC_0LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_05 : ~halts (TM_from_str "1RB0RF_0LC1LA_1LE1RD_1RC1RE_1RA0LB_1RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_1RE1LD_1LC1LE_1LA0RB_1LG0RC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_06 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1LB_0RD0LE_1LF0LG_1RA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1RD1RB_0LD0RE_1RF0RG_1LA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_07 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF0RD_1LE---_0LC1LF_1RA0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LF0LD_1RE---_0RC1RF_1LA0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3314_08 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE0LD_1RA1LC_1LD1RE_1RE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1RE0RD_1LA1RC_1RD1LE_1LE0LG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_09 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1LA_1LF0LB_1LG1LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1RA_1RF0RB_1RG1RG_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_10 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LA_1RD1LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RA_1LD1RG_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_11 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD1RE_1LE1RB_---1LF_1LC0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD1LE_1RE1LB_---1RF_1RC0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LG0LD_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RG0RD_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE1RF_1RB0LD_0LG0LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE1LF_1LB0RD_0RG0RD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_14 : ~halts (TM_from_str "1RB0RF_0RC1LC_1RD0RF_1RE1LG_1LB0LA_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_1LD0LF_1LE1RG_1RB0RA_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_15 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LD_0RE0LG_1LA0LB_0LC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1LD0RD_0LE0RG_1RA0RB_0RC1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_16 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD---_1LE0LE_1RA1LD_1LC1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD---_1RE0RE_1LA1RD_1RC1LG_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_17 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LA_0LE0RE_1LA1LE_0RG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RA_0RE0LE_1RA1RE_0LG0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_18 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0RG_0LE0LC_1RA1LE_1LC0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0LG_0RE0RC_1LA1RE_1RC0LE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_19 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LA_1LE0LG_1RA0LC_0RE0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RA_1RE0RG_1LA0RC_0LE0LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_20 : ~halts (TM_from_str "1RB0RF_1LC---_0LG0LD_1LE0LB_1RF1RG_1LC0RE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RG0RD_1RE0RB_1LF1LG_1RC0LE_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_21 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1LD_1LE1LD_1RA0LB_1RG1LE_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1RD_1RE1RD_1LA0RB_1LG1RE_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_22 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RC0LB_1LE0LE_1RA1LD_0RG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LC0RB_1RE0RE_1LA1RD_0LG1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_23 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0LE1LF_0RB1LB_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0RE1RF_0LB1RB_1RG0LE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3314_24 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA1LD_1RE1LC_0LC0RC_0RG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA1RD_1LE1RC_0RC0LC_0LG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
