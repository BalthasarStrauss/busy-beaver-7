(* CTL7D_1623.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1623) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_01 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG1RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG1LB_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LG_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RG_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_03 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RG_0LB0LF_1LE1RE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LG_0RB0RF_1RE1LE_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE0LE_1LB0RC_1LD1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1LE0RE_1RB0LC_1RD1RG_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_0RF0LE_1RD1LB_1RG0LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LB_0LF0RE_1LD1RB_1LG0RE_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RA0LE_1RB0LD_0RG1RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LA0RE_1LB0RD_0LG1LA_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_07 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RE0LD_1RF1LB_1RG1LF_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LE0RD_1LF1RB_1LG1RF_0RE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_08 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LD_1LE1RG_1RF0RC_1RA0LB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RD_1RE1LG_1LF0LC_1LA0RB_1RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1LA0LE_1RB0LF_0RD0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1RA0RE_1LB0RF_0LD0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_10 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LC_1RE0RB_1LF0RA_1RE0LB_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RC_1LE0LB_1RF0LA_1LE0RB_0RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_11 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RA_1LE0RB_1RF1RE_1LB0LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LA_1RE0LB_1LF1LE_1RB0RE_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_1RB0LC_0LF0RG_0RC0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_1LB0RC_0RF0LG_0LC0RG_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0RG0LE_1RB0LF_1LE1LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0LG0RE_1LB0RF_1RE1RC_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LE_0LG0RC_0LF0RF_1RA0LC_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RE_0RG0LC_0RF0LF_1LA0RC_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_15 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LD_1LE0RF_1RB0LF_0RG0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1RD_1RE0LF_1LB0RF_0LG0RE_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1623_16 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RG_1RE0LE_1LD1LF_0LD1LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LG_1LE0RE_1RD1RF_0RD1RB_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_17 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1623_18 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LD0LE_1LA1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LG_0RD0RE_1RA1RF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_19 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LF_1LE1RG_1LF0LG_0LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RF_1RE1LG_1RF0RG_0RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_20 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RB0LC_1RF0RG_1RB0RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1LB0RC_1LF0LG_1LB0LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_21 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RA_1LE0LF_0RG0LD_1LD0RC_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LA_1RE0RF_0LG0RD_1RD0LC_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_22 : ~halts (TM_from_str "1RB---_1RC0RF_0LC0RD_1RE0LF_1LD1RA_0RG0LD_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RC0LD_1LE0RF_1RD1LA_0LG0RD_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LB_1LA1LE_0LC0LE_1RG0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RB_1RA1RE_0RC0RE_1LG0LG_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1623_24 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_1LE1LF_0RC0LF_0LG1LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LA_1RE1RF_0LC0RF_0RG1RG_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
