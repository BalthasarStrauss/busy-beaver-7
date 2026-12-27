(* CTL7D_5215.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5215) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_00 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RE_1LA0LD_1RC0RF_1RG---_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LE_1RA0RD_1LC0LF_1LG---_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LF_0LE0RG_---1LC_0LC1RE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RF_0RE0LG_---1RC_0RC1LE_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_02 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RE_1LA0LD_1RG1RF_0RD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD0LE_1RA0RD_1LG1LF_0LD1LA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0LE1LC_1RF0RF_0RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_0RE1RC_1LF0LF_0LG1LB_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1RC_0LC1LE_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1LC_0RC1RE_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LE_0LC1RC_1RF1LD_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RE_0RC1LC_1LF1RD_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_06 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0RA_1LA0LF_1RD0LB_0LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0LA_1RA0RF_1LD0RB_0RD1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5215_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RE_1RG1LC_1RF0LC_0RD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LE_1LG1RC_1LF0RC_0LD0RA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5215_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RE_1RC0LA_0RF0LE_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LE_1LC0RA_0LF0RE_1LD1LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1LA_1LE0LD_1LA0LF_1LC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD1RA_1RE0RD_1RA0RF_1RC0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_10 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_1LE---_1LF0LF_0RC0LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_1RE---_1RF0RF_0LC0RA_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_11 : ~halts (TM_from_str "1RB0LD_1LC---_1LD1RC_1LG0RE_0LF1RF_1LA0RC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RD1LC_1RG0LE_0RF1LF_1RA0LC_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_12 : ~halts (TM_from_str "1RB0LD_1LC---_1RE0RA_0RC1LF_1LD1RC_1LG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE0LA_0LC1RF_1RD1LC_1RG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RF0RA_1LE1LG_1LA0RA_0RA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1LF0LA_1RE1RG_1RA0LA_0LA0LC_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_14 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA0RD_---1RE_1LF1RF_1RG0LB_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA0LD_---1LE_1RF1LF_1LG0RB_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5215_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1LF_1LF0LE_1LD---_1LC1LG_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1RF_1RF0RE_1RD---_1RC1RG_1LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RG_1RB1RE_0LA1LF_0LD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LG_1LB1LE_0RA1RF_0RD0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5215_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LC_0RG1LB_0RF0LC_1RD---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RC_0LG1RB_0LF0RC_1LD---_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_18 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_---1LE_0LF1LG_1RB0LF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_---1RE_0RF1RG_1LB0RF_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_19 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_1RE1LE_0LF0LD_1RB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LG_1LE1RE_0RF0RD_1LB0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LE_1RB1LC_1LC1RE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0RE_1LB1RC_1RC1LE_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_21 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RG_1LB0LE_1RF0LA_1RD---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1LD0LG_1RB0RE_1LF0RA_1LD---_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5215_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RC_0LG0LE_1LB0LF_1RF0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LC_0RG0RE_1RB0RF_1LF0RB_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_23 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RG0LD_1LE0RC_1RA1LA_0LG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LG0RD_1RE0LC_1LA1RA_0RG0LA_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5215_24 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0LD_1LA0RA_1LF0LA_0LB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0RD_1RA0LA_1RF0RA_0RB1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
