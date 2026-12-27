(* CTL7D_5106.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5106) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5106_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RG1LD_1LE1LC_0LF1RE_0RA0LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LG1RD_1RE1RC_0RF1LE_0LA0RD_1LG0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LC1LD_1RE1LA_1RF0RF_0RB0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RC1RD_1LE1RA_1LF0LF_0LB0LG_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0RD_0LB1RA_1RF0RC_1LB0RC_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LE0LD_0RB1LA_1LF0LC_1RB0LC_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_03 : ~halts (TM_from_str "1RB---_0LC0RC_1RD1LB_1LE1RA_0LF0LE_1RF0RG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LD1RB_1RE1LA_0RF0RE_1LF0LG_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LB1LD_1LE0LD_1LA1LG_0RG1RB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RB1RD_1RE0RD_1RA1RG_0LG1LB_0LC0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_1RE0LG_1LC0RF_1RD0RA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_1LE0RG_1RC0LF_1LD0LA_0RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_06 : ~halts (TM_from_str "1RB---_0LC0RG_0RF0LD_1LE1LA_1LB1RF_1RG0RC_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LF0RD_1RE1RA_1RB1LF_1LG0LC_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_07 : ~halts (TM_from_str "1RB---_0LC1LF_0RD0LB_1RE1RG_1RA1RC_1LB0LE_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_0LD0RB_1LE1LG_1LA1LC_1RB0RE_1LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5106_08 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE1LB_0LG0LF_0RD0LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1LD0LB_1RE1RB_0RG0RF_0LD0RE_1LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_09 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE0LF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE0RF_1RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_10 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RA_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_11 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RA_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_12 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LB_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RB_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_13 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LD_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RD_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_14 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LD_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RD_0RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_15 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RF_0LB1LE_1RA0RG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_0RE0LF_0RB1RE_1LA0LG_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_16 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1RF_1LE0RC_0LA0LF_1LB1LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1LF_1RE0LC_0RA0RF_1RB1RG_0RE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_17 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0RE0RB_1LF0LA_0LG0LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0LE0LB_1RF0RA_0RG0RE_1RC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_18 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE1RG_1LF1RB_1LG0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE1LG_1RF1LB_1RG0RC_1LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_19 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LG_1RB0RB_1RF0RA_1LG0RC_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RG_1LB0LB_1LF0LA_1RG0LC_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5106_20 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RD_1LE0LG_1RF0LC_1RC0RA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LD_1RE0RG_1LF0RC_1LC0LA_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_21 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_0LD1LE_0LF0LE_1RA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_0RD1RE_0RF0RE_1LA---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_22 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB0LG_0LF0RF_0RA1RD_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB0RG_0RF0LF_0LA1LD_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_23 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RF_1LE0LG_1LB0LD_1RE0RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LF_1RE0RG_1RB0RD_1LE0LG_1RB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5106_24 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RF_1RE1RA_1LC0LE_1RD1LA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LF_1LE1LA_1RC0RE_1LD1RA_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
