(* CTL7D_5862.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5862) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_00 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_0RC1RD_1LB0RC_0LA0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RE0LD_0LC1LD_1RB0LC_0RA0RG_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_0RE1LE_1LB1LE_1RA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_0LE1RE_1RB1RE_1LA0LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_03 : ~halts (TM_from_str "1RB---_1LC1RE_0RF0LD_1LE1RG_0LF0LG_1RF0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LF0RD_1RE1LG_0RF0RG_1LF0LA_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RE1LD_1RE1LC_0RA1RF_1RD0LG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE1RD_1LE1RC_0LA1LF_1LD0RG_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LD_0RE0LE_1RA0LF_0RA0LC_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RD_0LE0RE_1LA0RF_0LA0RC_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_06 : ~halts (TM_from_str "1RB---_1RC0LC_0LD1RB_1LF1RE_1LD0RE_0LE1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD1LB_1RF1LE_1RD0LE_0RE1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RB_1LF1RE_1LD0RE_0LE1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LB_1RF1LE_1RD0LE_0RE1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5862_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1LE0LD_0RF0LG_0RB0RA_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_1RE0RD_0LF0RG_0LB0LA_1LF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RG1LF_0LA0LB_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_1LG0RE_0LG1RF_0RA0RB_0LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_10 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LG_1LC1RE_1RF0LC_1RD0LB_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RG_1RC1LE_1LF0RC_1LD0RB_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_11 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LF_1LE1RB_0RA1LC_0RC0LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RF_1RE1LB_0LA1RC_0LC0RG_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_12 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LE_1LD0RC_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD1RE_1RD0LC_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_13 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LE_1RE0RC_0LC0LF_1LA0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD1RE_1LE0LC_0RC0RF_1RA0RG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_0LG0LE_0LE1RA_1LF0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_0RG0RE_0RE1LA_1RF0LG_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_15 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RF_1LE1RA_0LE0LD_1LF0RB_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LF_1RE1LA_0RE0RD_1RF0LB_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_16 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RA_0RE0RB_1LF1LG_0LF0LC_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LA_0LE0LB_1RF1RG_0RF0RC_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5862_17 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RG_1RE1RA_1LF1RE_1LB0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LG_1LE1LA_1RF1LE_1RB0RF_1LG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LF_1LB0LE_0RB0LD_0RG1RA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RF_1RB0RE_0LB0RD_0LG1LA_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_19 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RB_1LC1LE_1LA1LF_0RF0RB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LB_1RC1RE_1RA1RF_0LF0LB_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5862_20 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RD1LB_1RB0RE_0LF1RF_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LD1RB_1LB0LE_0RF1LF_1LG0LD_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_21 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD0LG_1LE1RB_---0LF_1LA1LE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD0RG_1RE1LB_---0RF_1RA1RE_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5862_22 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LD0LB_1RF1LE_1RG0LA_0RB---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0RD0RB_1LF1RE_1LG0RA_0LB---_1RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_23 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RF_1LE1RD_0RG1LF_1RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LF_1RE1LD_0LG1RF_1LD0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5862_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RD_1RE1LE_1LF0LE_0RF0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LD_1LE1RE_1RF0RE_0LF0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
