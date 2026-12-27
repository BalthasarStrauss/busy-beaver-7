(* CTL7D_2918.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2918) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RF_1RE0LG_1LB0RD_1LG0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD1LF_1LE0RG_1RB0LD_1RG0LA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_01 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LD_0RG0RF_1RB0RA_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RD_0LG0LF_1LB0LA_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0LE1LC_0RA0LE_1RC1RG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0RE1RC_0LA0RE_1LC1LG_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LC_0LE1LB_0RA0LE_0RE1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RC_0RE1RB_0LA0RE_0LE1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_04 : ~halts (TM_from_str "1RB---_0LC1RF_1RE1LD_1LB0RC_1RD0RA_0LD0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1LE1RD_1RB0LC_1LD0LA_0RD0RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_05 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RE_1LC1RG_0LD1LF_0RE0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LE_1RC1LG_0RD1RF_0LE0RF_0LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_06 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_07 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LF1RA_1RB0LC_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RF1LA_1LB0RC_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LF_1LE1RB_0LA1LG_1LC1LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1RF_1RE1LB_0RA1RG_1RC1RD_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_09 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE0LF_1RF0LB_1RG0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD0RF_1LE0RF_1LF0RB_1LG0RC_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2918_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_1RB0LF_1RC0RA_1LD0LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_1LB0RF_1LC0LA_1RD0RF_0RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LC_0LE1LD_0RA0LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RC_0RE1RD_0LA0RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LC_0LE1LD_0RA0LE_1RG1RF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RC_0RE1RD_0LA0RE_1LG1LF_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_0RE1RA_1LF1RC_1LG1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LE_0LE1LA_1RF1LC_1RG1RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_14 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RF1RG_1RB1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LF1LG_1LB1LA_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_15 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RD_1RE1RD_0RA0LF_0LE1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LD_1LE1LD_0LA0RF_0RE1RG_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_16 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RA_1LE0LE_0LF0LD_0RA0LB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LA_1RE0RE_0RF0RD_0LA0RB_0RC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_17 : ~halts (TM_from_str "1RB---_0RC1RA_1LC0RD_0LG0LE_0LF0RE_1LD0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RC0LD_0RG0RE_0RF0LE_1RD0RC_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_18 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_0LE0LD_1RG1RF_1LD0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_0RE0RD_1LG1LF_1RD0LA_0LE0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_19 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_1LE0RD_0LE1LF_1LG1RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_1RE0LD_0RE1RF_1RG1LD_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_20 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_0LE0LF_1RG1LF_1RD0LD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_0RE0RF_1LG1RF_1LD0RD_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_21 : ~halts (TM_from_str "1RB---_1LB0RC_1RD0LC_1RE0LF_1LD1RA_1LD1LG_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1LD0RC_1LE0RF_1RD1LA_1RD1RG_1LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_22 : ~halts (TM_from_str "1RB---_1LC0LB_1LG1RD_1RF1LE_0LA0LD_1RC0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RG1LD_1LF1RE_0RA0RD_1LC0LG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2918_23 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1RA1LF_0LD0RC_1LG0RC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LF0RD_1LA1RF_0RD0LC_1RG0LC_1RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2918_24 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RG0RE_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LG0LE_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
