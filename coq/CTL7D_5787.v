(* CTL7D_5787.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5787) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_00 : ~halts (TM_from_str "1RB---_1LC1LB_0LG0RD_1RF0LE_0RD1LE_0RB1RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RG0LD_1LF0RE_0LD1RE_0LB1LD_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_1RC1RD_0RD1LB_0LA0LG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RE0LD_1LC1LD_0LD1RB_0RA0RG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LD1RE_1RF0LB_1RG0RA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_1RD1LE_1LF0RB_1LG0LA_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5787_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF1LC_0RG1LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF1RC_0LG1RB_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1LD_1LE0LC_1LA0RC_0RF0RG_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF1RD_1RE0RC_1RA0LC_0LF0LG_1LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_05 : ~halts (TM_from_str "1RB---_1LC1RB_1RD1LD_1RE1LG_0RE0RF_0LE1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LD1RD_1LE1RG_0LE0LF_0RE1RA_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_06 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RB_1LE0RG_0LF0LE_1RA0LB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0LB_1RE0LG_0RF0RE_1LA0RB_0LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5787_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1RF_0RF0RG_1LB0LB_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1LF_0LF0LG_1RB0RB_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_08 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_1RB0RB_1LC0RF_1LG0RE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF1RD_1LB0LB_1RC0LF_1RG0LE_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_0LB1LA_1LG0RF_1LD1RG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LE0RD_0RB1RA_1RG0LF_1RD1LG_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0LD_0LE0LC_0RC1LD_0LG1RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF0RD_0RE0RC_0LC1RD_0RG1LF_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_11 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RD_1RA1LE_0LF0LE_0RG0LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LD_1LA1RE_0RF0RE_0LG0RG_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RE0LE_0RB1LB_0LA1RB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_0LE0RE_0LB1RB_0RA1LB_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_1RD1RE_0RB1LF_0LE0LC_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_1LD1LE_0LB1RF_0RE0RC_0RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1LF_0RC0RE_1LG0RD_0LF1RA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1RF_0LC0LE_1RG0LD_0RF1LA_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_15 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LB1LF_1LE0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RA0RE_1RB1RF_1RE0RG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_16 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RC_1LF1LE_1RB0LD_1LA0LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LC_1RF1RE_1LB0RD_1RA0RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_17 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RG_1LE1RC_0RD0LF_0LD0LE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LG_1RE1LC_0LD0RF_0RD0RE_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1LA1LE_0RE0RB_1LG1RF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1RA1RE_0LE0LB_1RG1LF_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_19 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RA_1LB0RB_1LF1RB_0RD0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LA_1RB0LB_1RF1LB_0LD0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RF_1LE0RC_0RG0LF_1LD0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LF_1RE0LC_0LG0RF_1RD0RE_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5787_21 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1RE_1RD0LA_0RB---_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1LE_1LD0RA_0LB---_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_22 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1LE_0RE1LB_1RA0RF_---1RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1RE_0LE1RB_1LA0LF_---1LG_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5787_23 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RC_---0RF_0RC0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LC_---0LF_0LC0LD_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5787_24 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD---_1LE0RG_0RB0LF_1LD0LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD---_1RE0LG_0LB0RF_1RD0RD_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
