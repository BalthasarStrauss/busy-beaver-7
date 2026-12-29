(* CTL7D_6919.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6919) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_00 : ~halts (TM_from_str "1RB---_0LC0RA_0RE0LD_1LC0LB_0LG0RF_1RE0RG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_0LE0RD_1RC0RB_0RG0LF_1LE0LG_1LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_01 : ~halts (TM_from_str "1RB---_0LC0RG_0RB1RD_1LE1RB_0LF1LD_1RC0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LB1LD_1RE1LB_0RF1RD_1LC0RD_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_02 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1LD1LE_1LF1LA_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_1RD1RE_1RF1RA_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1LD1LE_1RF1LA_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_1RD1RE_1LF1RA_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RA_0RE0LE_1LF0LF_1LG0LC_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LA_0LE0RE_1RF0RF_1RG0RC_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE1LF_1RD0LD_0RE0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE1RF_1LD0RD_0LE0LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE0LF_1LF0LC_1RG0RF_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LD_0RE0RF_1RF0RC_1LG0LF_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6919_07 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RA_1RE1RF_0LF0RC_1RA1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LA_1LE1LF_0RF0LC_1LA1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_08 : ~halts (TM_from_str "1RB---_0RC1LF_0LD0LA_1RE1RF_1LB0LB_1LE0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0RD0RA_1LE1LF_1RB0RB_1RE0LG_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LC_1LE0RG_0RD0LF_1RG1LC_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RC_1RE0LG_0LD0RF_1LG1RC_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6919_10 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RC_1RE1RE_1LF0LE_0RG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LC_1LE1LE_1RF0RE_0LG0RE_1LC1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_11 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_1LE0LG_0LC0RB_1LD0RE_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_1RE0RG_0RC0LB_1RD0LE_0RF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6919_12 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LG_0RE1RD_0RF0RG_1LA0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RG_0LE1LD_0LF0LG_1RA0RD_1LB0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_13 : ~halts (TM_from_str "1RB---_1LB1LC_0RD1RE_0LF0LE_1RC0RF_1RA0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0LD1LE_0RF0RE_1LC0LF_1LA0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_14 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1RE0LC_1LF1RG_0RG0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LC_1LE0RC_1RF1LG_0LG0RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_15 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0RE1LB_1RF0RE_1RG0RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RA_0LE1RB_1LF0LE_1LG0LG_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_16 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1RD_1LG1LE_1LA1RF_0RF0RB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1LD_1RG1RE_1RA1LF_0LF0LB_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6919_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LC0LD_1LA1LG_0RE1RF_1LD0LC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RC0RD_1RA1RG_0LE1LF_1RD0RC_1LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_18 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA0LG_1RF0RE_1RG0RD_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA0RG_1LF0LE_1LG0LD_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0RD_1LB0LE_1LD1LA_1RG0RB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LB0LD_1RB0RE_1RD1RA_1LG0LB_0RD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_20 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LA_1LA1RF_1RG0RD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RA_1RA1LF_1LG0LD_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_21 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LG_0RC1RF_0RA0RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RG_0LC1LF_0LA0LB_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6919_22 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RB0RE_1RF0RE_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_1LB0LE_1LF0LE_1LG0LC_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6919_23 : ~halts (TM_from_str "1RB---_1LC1LE_0LF0LD_0RA0RG_1RD1LB_1RE0LE_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RF0RD_0LA0LG_1LD1RB_1LE0RE_1LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6919_24 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_1RD0RF_0RE1RA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_1LD0LF_0LE1LA_0LC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
