(* CTL7D_187.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 187) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_00 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LE0RE_0LF1RE_0RA0LG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RE0LE_0RF1LE_0LA0RG_0RB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_01 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LE0RE_0LF1RE_0RA0LG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RE0LE_0RF1LE_0LA0RG_1RD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_02 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LE0RE_0LF1RE_0RA0LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RE0LE_0RF1LE_0LA0RG_1RD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_187_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RB_0LE1LF_0LA0RA_0LE1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LB_0RE1RF_0RA0LA_0RE1RG_0RB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_04 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RB_1LE0LG_1LG0RF_0RA0LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LB_1RE0RG_1RG0LF_0LA0RB_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_05 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RB_1LE0LG_1LG0RF_0RA1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LB_1RE0RG_1RG0LF_0LA1RD_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_06 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RA_1LE0LG_1RF0LF_0RA0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0LA_1RE0RG_1LF0RF_0LA0RD_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_07 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RA_1LE0LG_1RF0LF_1LB0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0LA_1RE0RG_1LF0RF_1RB0RD_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_08 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RB_1LE1LD_1RC1LF_0LD1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LB_1RE1RD_1LC1RF_0RD1RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_09 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LF_1RE1RG_0LF0LF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD0RF_1LE1LG_0RF0RF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_10 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LF_0LE1LG_0LA1LE_1LF0LE_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RF_0RE1RG_0RA1RE_1RF0RE_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LF_0LE0RE_0RA0LF_1RA1LG_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RF_0RE0LE_0LA0RF_1LA1RG_1RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_12 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RA_1LE1RB_0RE0LF_1LG1LD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LA_1RE1LB_0LE0RF_1RG1RD_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_13 : ~halts (TM_from_str "1RB---_0RC1RE_0RD1RC_1LE1RA_0LF0LG_1LB0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD1LC_1RE1LA_0RF0RG_1RB0LA_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_14 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LF_0RB1LA_1RF0RB_1LG1LE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RF_0LB1RA_1LF0LB_1RG1RE_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_187_15 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RA_0RE0LG_1RF0LD_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LA_0LE0RG_1LF0RD_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_187_16 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RG_0LB0RB_1LF0RB_1RA0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LG_0RB0LB_1RF0LB_1LA0RF_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_17 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RG_0LE0LF_0RA0LC_1LF1LC_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LG_0RE0RF_0LA0RC_1RF1RC_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_18 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RG_0LE0LF_0RA0LC_1RC1LC_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LG_0RE0RF_0LA0RC_1LC1RC_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_19 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LF_1LE0RC_1LF0RB_1LC0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RF_1RE0LC_1RF0LB_1RC0RG_1RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_20 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RA_1LE0LF_0RG0LF_0LD0RA_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LA_1RE0RF_0LG0RF_0RD0LA_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_21 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LE_0RE1LA_1LG1LF_1RE0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RE_0LE1RA_1RG1RF_1LE0LB_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_22 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LE_1RE1LA_1LG1LF_1RE0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RE_1LE1RA_1RG1RF_1LE0LB_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_23 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LA_0LD1LE_0LA0LG_0RF0RC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RA_0RD1RE_0RA0RG_0LF0LC_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_187_24 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LC_1LD0LE_0LF1LC_0RG1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RC_1RD0RE_0RF1RC_0LG1LA_1LE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
