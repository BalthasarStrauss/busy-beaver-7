(* CTL7D_3785.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3785) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3785_00 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1RE_1RF0LE_1LD0LC_0RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD1LE_1LF0RE_1RD0RC_0LA0LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_01 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RF_1LE0LE_1RF0LD_1RB1RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD1LF_1RE0RE_1LF0RD_1LB1LG_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_02 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0LE_1LA1LD_0LF0RD_1RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD0RE_1RA1RD_0RF0LD_1LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_03 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD0LD_1RF1LE_---0LC_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD0RD_1LF1RE_---0RC_1RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_04 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_1RE1LC_1RG1RF_0LD0LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0LF1RD_1LE1RC_1LG1LF_0RD0RA_1LA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_05 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RC1LD_1LE0LA_1RF0LD_1RB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LC1RD_1RE0RA_1LF0RD_1LB0LE_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_06 : ~halts (TM_from_str "1RB0RC_0LC1LC_0LD1LC_1RE0LE_1RF0LG_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_0RD1RC_1LE0RE_1LF0RG_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_07 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RD1LB_1LE1LB_---1LF_1RF0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1LD1RB_1RE1RB_---1RF_1LF0RG_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_08 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RF1LD_1LA0RG_---1RC_0RA0LC_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LF1RD_1RA0LG_---1LC_0LA0RC_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_09 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD0LC_1RE1LF_1LD0RA_0RC0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1LD0RC_1LE1RF_1RD0LA_0LC0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_10 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LD_1RE0LG_1LF0LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RD_1LE0RG_1RF0RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_11 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LF_1RE1LA_1LC0LA_0LG1LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RF_1LE1RA_1RC0RA_0RG1RC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_12 : ~halts (TM_from_str "1RB0RC_0RC0LA_1LD1RF_1LE---_1LB0LB_1RG0RB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1RD1LF_1RE---_1RB0RB_1LG0LB_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3785_13 : ~halts (TM_from_str "1RB0RC_0RC0LB_0LD1RE_1RE1RA_1LF1RG_1LB1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_0RD1LE_1LE1LA_1RF1LG_1RB1RF_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_14 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE1LD_1RC0RG_1LE0RD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LF1RD_0RE1RD_1LC0LG_1RE0LD_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_15 : ~halts (TM_from_str "1RB0RC_1LA0RC_0LD1RD_0RE1RB_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_0RD1LD_0LE1LB_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_16 : ~halts (TM_from_str "1RB0RC_1LA0RE_0RF1LD_1LB0LC_1LC1RE_1LE1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_0LF1RD_1RB0RC_1RC1LE_1RE1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_17 : ~halts (TM_from_str "1RB0RC_1LC---_1LF0RD_0LG0RE_1LC1LG_0LD1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RF0LD_0RG0LE_1RC1RG_0RD1RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_18 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LB1LD_1RC0LF_0LE0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RB1RD_1LC0RF_0RE0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_19 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LG_1LC1LF_0LA1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RG_1RC1RF_0RA1RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3785_20 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LC0RD_1LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RC0LD_1RG0LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3785_21 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1RD1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1LD1RC_1RG1LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3785_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_1LE1RF_0LC0LE_1RC1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LA0RD_1RE1LF_0RC0RE_1LC1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_23 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LC1LE_1LF0LC_---1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_1RC1RE_1RF0RC_---1RG_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3785_24 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD0LB_---0RE_1RF0RF_0LG1LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LD0RB_---0LE_1LF0LF_0RG1RA_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
