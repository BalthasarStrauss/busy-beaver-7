(* CTL7D_1317.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_00 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1RC_1LE1RG_1RB0LF_1LC0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1LC_1RE1LG_1LB0RF_1RC0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_01 : ~halts (TM_from_str "1RB---_1LC0LE_1RA1LD_0RE1LG_1RD0LF_0LE1RC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LA1RD_0LE1RG_1LD0RF_0RE1LC_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_02 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LD_1RE0LE_1RF1RB_1RG0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RD_1LE0RE_1LF1LB_1LG0RC_0LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1317_03 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE0LA_1LC0LG_1RA1RB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LF0RD_1RE0RA_1RC0RG_1LA1LB_0RC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LA_1LF0LB_1LB1LE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE0RA_1RF0RB_1RB1RE_1LB1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_05 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_1RE0LE_0RB0LG_1RB0LF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LF0RD_1LE0RE_0LB0RG_1LB0RF_1RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_06 : ~halts (TM_from_str "1RB---_1LC0RD_1RF1LA_0RC0LE_1LD0LF_1LE0RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF1RA_0LC0RE_1RD0RF_1RE0LG_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LC_0LE1RE_1RF1RA_1LG0RF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RC_0RE1LE_1LF1LA_1RG0LF_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LC_1RD1LE_0LG1RF_1RG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RC_1LD1RE_0RG1LF_1LG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LC1RG_0RF1LC_1RG0RC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_0RC1LG_0LF1RC_1LG0LC_0RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RG0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LG0RG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_1LC0RF_1RA0LD_0LE0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE1RD_1RC0LF_1LA0RD_0RE0LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE0LG_0LE1RA_0RC1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG0RD_1LE0RG_0RE1LA_0LC1LD_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_1LE0LC_0RB1LA_0LE1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_1RE0RC_0LB1RA_0RE1LG_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE0LA_0LC0LB_1RB0RD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE0RA_0RC0RB_1LB0LD_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1RE0LA_0RC1LF_1LB1RF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_1LE0RA_0LC1RF_1RB1LF_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1317_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RB1LE_1LF0LD_0LC0LA_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LB1RE_1RF0RD_0RC0RA_0LB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1317_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LD_0RF1RE_1LA0RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RD_0LF1LE_1RA0LE_1LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_18 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0LB_1RE1RG_0RF1LD_1RD0LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RD0RB_1LE1LG_0LF1RD_1LD0RD_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_19 : ~halts (TM_from_str "1RB---_1LC1LE_1RG0LD_1LE0LC_1RF1LC_1RA0RE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LG0RD_1RE0RC_1LF1RC_1LA0LE_0LD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_20 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1RD_1RF1LE_0LB1LD_0RG0LC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RD1LD_1LF1RE_0RB1RD_0LG0RC_1RA0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_21 : ~halts (TM_from_str "1RB---_1LC1RC_1RF0LD_1LE0LD_1LB1LE_1RA0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LF0RD_1RE0RD_1RB1RE_1LA0LG_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1RF0RB_1RG1LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1LF0LB_1LG1RD_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_23 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1LC0LG_1RE1RF_0RC1RA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1RC0RG_1LE1LF_0LC1LA_1RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1317_24 : ~halts (TM_from_str "1RB---_1LC1RF_0LB1LD_1RE0LD_0RF1RC_1RG0RA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RB1RD_1LE0RD_0LF1LC_1LG0LA_0RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
