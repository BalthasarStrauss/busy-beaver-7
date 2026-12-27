(* CTL7D_4219.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4219) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_00 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LF_1LA0RC_1LF1RE_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0RD0RF_1RA0LC_1RF1LE_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_01 : ~halts (TM_from_str "1RB1LC_1RC0RE_0RD0RG_1LA0LG_1LF0RC_1LD---_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0LD0LG_1RA0RG_1RF0LC_1RD---_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0RD_1LB0RA_---1LF_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0LD_1RB0LA_---1RF_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LG_1RE0LD_0LF---_1LG1RF_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RG_1LE0RD_0RF---_1RG1LF_0LG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4219_04 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1LF1LE_0RA1LD_1LA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LF_1RF1RE_0LA1RD_1RA0RD_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD1LE_1LA1LD_0LG0LA_0RF1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD1RE_1RA1RD_0RG0RA_0LF1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_06 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RD_0RE1LG_0RF1LA_1LB---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LD_0LE1RG_0LF1RA_1RB---_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_07 : ~halts (TM_from_str "1RB1LD_0LC0RD_0RA1LC_1RE0LE_1RG1LF_---0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_0LA1RC_1LE0RE_1LG1RF_---0RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4219_08 : ~halts (TM_from_str "1RB1LD_0LC0RE_---0LD_1LA0RC_1RF0RA_1RG0LC_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_---0RD_1RA0LC_1LF0LA_1LG0RC_1RE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_09 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_1LA0LE_1LA1RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_1RA0RE_1RA1LF_1RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_10 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1LC_1LA0LF_0RA1RB_0RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1RC_1RA0RF_0LA1LB_0LA1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_11 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RF_1RA1RE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LF_1LA1LE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD---_0LE1LA_1RF1LE_0RG0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD---_0RE1RA_1LF1RE_0LG0RD_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_13 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RD_1LE0LA_1LG1LF_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0LD_1RE0RA_1RG1RF_1RA0RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4219_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_0LD1RF_1LE1LA_0LA0LD_1RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_0RD1LF_1RE1RA_0RA0RD_1LG0LC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_15 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD0RB_1LA---_0LF1LE_1RB0LG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD0LB_1RA---_0RF1RE_1LB0RG_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_16 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_1LE---_0LA1LF_0RA0LE_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_1RE---_0RA1RF_0LA0RE_0LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_17 : ~halts (TM_from_str "1RB1LD_1LC---_1LE0RA_0RD1RC_0LF1LC_0LG0RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RE0LA_0LD1LC_0RF1RC_0RG0LC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4219_18 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1RC0LA_1RG0RF_1RC1RB_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1LC0RA_1LG0LF_1LC1LB_1RD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_19 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LC1RE_0RG1LF_0RD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RC1LE_0LG1RF_0LD1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_20 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA0RD_0LG1LE_0LB---_0RA0RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA0LD_0RG1RE_0RB---_0LA0LD_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_21 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1LD_1RE0LA_0LD0RF_1RA0LD_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1RD_1LE0RA_0RD0LF_1LA0RD_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4219_22 : ~halts (TM_from_str "1RB1LD_1LC1LB_---1LD_1RE1LG_1RA1RF_0RB0RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---1RD_1LE1RG_1LA1LF_0LB0LD_0LC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_23 : ~halts (TM_from_str "1RB1LD_1LC1LD_---0RA_0LE0RE_1RF0LF_1RG1LC_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_---0LA_0RE0LE_1LF0RF_1LG1RC_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4219_24 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RG1LD_1LA0LA_0RB0RF_0RC0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LG1RD_1RA0RA_0LB0LF_0LC0RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
