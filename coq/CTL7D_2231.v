(* CTL7D_2231.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2231) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB1LD_1LA0LE_1LF1RC_1RG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB1RD_1RA0RE_1RF1LC_1LG1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB1LD_1LA0LC_1RD0RB_---1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB1RD_1RA0RC_1LD0LB_---1RG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RB1LD_1LE1LC_0RA0LC_1RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LB1RD_1RE1RC_0LA0RC_1LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_03 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_---1LF_1RC0LA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_---1RF_1LC0RA_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_04 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE0LF_1RC0LD_0LD0RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE0RF_1LC0RD_0RD0LE_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_05 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RE_0LE1RG_1LA---_1RC0LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LE_0RE1LG_1RA---_1LC0RB_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_06 : ~halts (TM_from_str "1RB0LF_1RC0LB_1LD1RC_1RG1LE_1RF1LA_0LD0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1RD1LC_1LG1RE_1LF1RA_0RD0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RG_1LE0RE_0LF0LF_1RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD0LG_1RE0LE_0RF0RF_1LA0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2231_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_0RE0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_0LE0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_09 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0LG_1LE1LD_0RA0LC_1RE1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0RG_1RE1RD_0LA0RC_1LE1RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2231_10 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0LF_0RE0RA_1RF1RD_1LA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0RF_0LE0LA_1LF1LD_1RA0LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RG_0LE1LD_1LA1LE_1RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LG_0RE1RD_1RA1RE_1LA0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1LD_1LE0RE_0LA0LB_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1RD_1RE0LE_0RA0RB_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE0RG_0LF0LE_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE0LG_0RF0RE_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2231_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RG_0RE---_1LF0LA_1LA1LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LG_0LE---_1RF0RA_1RA1RE_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_1LB0LD_1RF1RE_1RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_1RB0RD_1LF1LE_1LB0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LC1LD_0LE0LD_1LA1RE_0RE0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RC1RD_0RE0RD_1RA1LE_0LE0RG_0RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_1LE0LD_1LA0LG_0LC0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_1RE0RD_1RA0RG_0RC0RD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_19 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB0RA_1RC1LE_1LC0LC_1LG---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB0LA_1LC1RE_1RC0RC_1RG---_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_20 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_1LA0LD_1RF0RG_0LC1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LA_1RA0RD_1LF0LG_0RC1RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_1LA0LD_1RF1RG_0LC1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LA_1RA0RD_1LF1LG_0RC1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD1LA_0RG1LE_---0RB_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RD1RA_0LG1RE_---0LB_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LE1LD_1LA1RE_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RE1RD_1RA1LE_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2231_24 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RG_0LB0LE_---1LF_1RC1LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LG_0RB0RE_---1RF_1LC1RA_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
