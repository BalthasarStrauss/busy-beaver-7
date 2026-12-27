(* CTL7D_5140.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5140) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_00 : ~halts (TM_from_str "1RB1RA_1RC1RF_1RD---_1LE0LG_1LA0LE_1RG0RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1LD---_1RE0RG_1RA0RE_1LG0LA_1RD1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_01 : ~halts (TM_from_str "1RB1RB_1RC1RE_1RD0RC_0LE1LD_1LB1LF_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LE_1LD0LC_0RE1RD_1RB1RF_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_02 : ~halts (TM_from_str "1RB1RC_0LC0RC_1RD1LB_1LE1RG_0LF0LE_1RF0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1LD1RB_1RE1LG_0RF0RE_1LF0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_03 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LD1RD_1LE0LC_1RF0LB_0RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1RD1LD_1RE0RC_1LF0RB_0LA1LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_04 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RA_1RE0LF_1LA0LA_1LF1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD1LA_1LE0RF_1RA0RA_1RF1RE_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_05 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RF1LD_0RA0LE_1LD1LC_---0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1LF1RD_0LA0RE_1RD1RC_---0LG_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_06 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RG_---0LE_1LF0LA_0LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LG_---0RE_1RF0RA_0RA0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_07 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD1LB_1RE0LD_0RA---_1RC0LG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0LD1RB_1LE0RD_0LA---_1LC0RG_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_08 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RF0LD_1RE1LG_0RA---_1LD0RC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LF0RD_1LE1RG_0LA---_1RD0LC_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_09 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RG_0LE---_1LF1LE_0LG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LG_0RE---_1RF1RE_0RG0RA_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LF0RA_0LE1RA_---0RB_1LG0LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RF0LA_0RE1LA_---0LB_1RG0RE_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF0LD_1LA1LG_0RC0LE_1RD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LF0RD_1RA1RG_0LC0RE_1LD1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_12 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE0RE_1RG1RA_0LD1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_1LE0LE_1LG1LA_0RD1RB_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RC0LD_1RA0LE_0LG0LF_---1RC_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LC0RD_1LA0RE_0RG0RF_---1LC_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_14 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LF0LD_1RA0LE_0LG0RC_0RE---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RF0RD_1LA0RE_0RG0LC_0LE---_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_15 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0RA_1LG1RF_0RE0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0LA_1RG1LF_0LE0RA_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_16 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0RA_1LG1RF_0RE0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0LA_1RG1LF_0LE0RG_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_17 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LA1LE_1LC0RF_0LD1LA_---0LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RA1RE_1RC0LF_0RD1RA_---0RG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_18 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD0RE_1LE0LA_1RC0RF_1RG0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0RC_1RD0LE_1RE0RA_1LC0LF_1LG0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_19 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1LE_0RA0LC_1RF1LD_---0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1RE_0LA0RC_1LF1RD_---0LG_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_20 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RD1LB_0LA1RA_0RF0LB_0RD1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0LD1RB_0RA1LA_0LF0RB_0LD1LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_21 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LD_0RB0LF_0RC1RF_0RG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA1RD_0LB0RF_0LC1LF_0LG0RB_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_22 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RE1LD_0LB1RB_---0RF_0RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LE1RD_0RB1LB_---0LF_0LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5140_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE1LG_1LF1RE_1RD0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE1RG_1RF1LE_1LD0RB_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5140_24 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RG1RF_0RC---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LG1LF_0LC---_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
