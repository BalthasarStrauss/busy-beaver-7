(* CTL7D_2842.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2842) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2842_00 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1RB_0RA1LE_0LF1LA_1RB0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1LB_0LA1RE_0RF1RA_1LB0RG_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LG0LD_1LE0LC_0RF1RG_0LG1RE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RG0RD_1RE0RC_0LF1LG_0RG1LE_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LC_0LE0LF_1LA1RF_1RG0RA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RC_0RE0RF_1RA1LF_1LG0LA_1RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2842_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0RG_1LD1RF_1RE0LC_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0LG_1RD1LF_1LE0RC_0RG0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2842_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_0RC0LF_1RF1RD_1LG0LB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_0LC0RF_1LF1LD_1RG0RB_1LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LE1LF_1RA1LC_1RG0LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_0RE1RF_1LA1RC_1LG0RF_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE0RB_0LB0LE_0LG1RF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE0LB_0RB0RE_0RG1LF_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LD_0LE0LC_0LC1RA_0LD1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD1RD_0RE0RC_0RC1LA_0RD1LG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LG_0LB0RC_1RG1RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_1RC0RG_0RB0LC_1LG1LA_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_09 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_1RE1LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_1LE1RC_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0LC0RE_1RA0RF_1RG1LC_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_0RC0LE_1LA0LF_1LG1RC_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2842_11 : ~halts (TM_from_str "1RB---_1LC1LB_0RE0LD_0RA0LG_0RD1RF_0RG1RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LE0RD_0LA0RG_0LD1LF_0LG1LE_0RD0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2842_12 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1RB0LG_1LF1RE_1LG0RF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1LB0RG_1RF1LE_1RG0LF_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_13 : ~halts (TM_from_str "1RB---_1LC1LD_0RD0LB_1LE0LD_1RF1LC_1RG0RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LD0RB_1RE0RD_1LF1RC_1LG0LE_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_14 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1RD_1LE0LB_0LF1RG_1LG1RC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LF1LD_1RE0RB_0RF1LG_1RG1LC_1RA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_15 : ~halts (TM_from_str "1RB---_1LC1LE_0LA1RD_0RB1RE_1LF0RC_1RE1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RA1LD_0LB1LE_1RF0LC_1LE1RG_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_16 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RC1LE_---0RB_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LC1RE_---0LB_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_17 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_0RE1RC_1RF0LF_1RD1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_0LE1LC_1LF0RF_1LD1LG_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_18 : ~halts (TM_from_str "1RB---_1LC1RC_0RA0RD_1RE1LE_1RE1LF_1LE0LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LA0LD_1LE1RE_1LE1RF_1RE0RG_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_19 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LB1LC_0RA0RF_1RG0RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_1RB1RC_0LA0LF_1LG0LC_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_20 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_1RB0LG_0RB0RF_1LA0LC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF1RD_1LB0RG_0LB0LF_1RA0RC_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_21 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LC_0LE0RE_0RF0LC_1RB0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RC_0RE0LE_0LF0RC_1LB0LG_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_22 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1LC_0LF1LE_1LD0LD_0RA0LC_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LD1RC_0RF1RE_1RD0RD_0LA0RC_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2842_23 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1LE0LA_0LF0RE_1RG0LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_1RE0RA_0RF0LE_1LG0RD_0LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2842_24 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1LC1LG_0LF0LE_1RF1RC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE1RD_1RC1RG_0RF0RE_1LF1LC_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
