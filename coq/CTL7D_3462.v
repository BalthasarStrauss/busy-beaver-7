(* CTL7D_3462.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0RA_1LE1RG_1LF0LD_1RG0LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD0LA_1RE1LG_1RF0RD_1LG0RE_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_01 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RF_1RB1LE_1RB0LD_0RG1RB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LF_1LB1RE_1LB0RD_0LG1LB_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1LD_1LB0RF_1RD0RB_0RE1RA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE1RD_1RB0LF_1LD0LB_0LE1LA_0LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RC1RD_0RE0RG_1LF1RA_0LB0LD_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LC1LD_0LE0LG_1RF1LA_0RB0RD_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1RC_1LE1LD_1RB0LC_0RA1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1LC_1RE1RD_1LB0RC_0LA1LG_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RF1LD_1LE0LB_1RC1LC_0RA0LC_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LF1RD_1RE0RB_1LC1RC_0LA0RC_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RF0LD_1LE0LB_0RF0RC_0RG1LA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LF0RD_1RE0RB_0LF0LC_0LG1RA_1LD0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_07 : ~halts (TM_from_str "1RB---_0LC1LE_1RA0RD_1LB1RE_1RF0LB_1RC1RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LA0LD_1RB1LE_1LF0RB_1LC1LG_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_08 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE0LB_1RD0RF_0RC1RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1LC_1LE0RB_1LD0LF_0LC1LA_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_10 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1LE0RA_0RF0LD_0LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_1RE0LA_0LF0RD_0RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1LE0RC_1LB1LE_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_1RE0LC_1RB1RE_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_12 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RA_0LE0LD_1LF0LA_0LG1RD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LA_0RE0RD_1RF0RA_0RG1LD_0LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3462_13 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LC_1RE0LC_1RC0RF_1RG0RA_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RC_1LE0RC_1LC0LF_1LG0LA_1LE0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RB_1LE1LG_1RF0LD_1RA1RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LB_1RE1RG_1LF0RD_1LA1LB_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_15 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LC_0LE1RC_0LF1LE_1RA1RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RC_0RE1LC_0RF1RE_1LA1LC_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_16 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LG_1RE0LF_1LD0RB_0LC1LF_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RG_1LE0RF_1RD0LB_0RC1RF_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_17 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_1LE1LG_0RF1LC_1RA1RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_1RE1RG_0LF1RC_1LA1LB_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_18 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LG_0RE0LE_1LC1RF_1RC0RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RG_0LE0RE_1RC1LF_1LC0LF_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3462_19 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1RD0LE_1LG0RF_0RE1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1LD0RE_1RG0LF_0LE1LG_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_20 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_0LC1LG_1RE0RF_1LA0RA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE0RD_0RC1RG_1LE0LF_1RA0LA_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_21 : ~halts (TM_from_str "1RB---_1LC0LG_0LA1LD_1LE0RB_1RF0LB_0LA0RG_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RA1RD_1RE0LB_1LF0RB_0RA0LG_0LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3462_22 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RF1RE_0RD0RB_0RA1LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1LF1LE_0LD0LB_0LA1RG_1LE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3462_23 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LD_1RE0LF_1RB1RG_0RA0LE_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LD0RD_1LE0RF_1LB1LG_0LA0RE_0RF1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3462_24 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LA_0LF0LE_0RC0LB_1RG0LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RA_0RF0RE_0LC0RB_1LG0RG_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
