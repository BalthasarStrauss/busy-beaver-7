(* CTL7D_2100.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2100) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0RE_0LE0LD_1LF1RG_1RC0LF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_1RD0LE_0RE0RD_1RF1LG_1LC0RF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_01 : ~halts (TM_from_str "1RB---_0LC0LC_1RE0RD_1RC0LG_1RF1RE_1LD1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1LE0LD_1LC0RG_1LF1LE_1RD1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0RD_1RC0LG_1RF1RE_1LD1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE0LD_1LC0RG_1LF1LE_1RD1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_03 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LD_1LC0RB_1RG0RF_1LB1RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LE1RD_1RC0LB_1LG0LF_1RB1LE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_04 : ~halts (TM_from_str "1RB---_0LC0RE_0RC0LD_1LE0LG_1RF1LC_1RD1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LC0RD_1RE0RG_1LF1RC_1LD1LE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_05 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LB_1LE1LC_0RF1RB_1LC1RE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RD1RB_1RE1RC_0LF1LB_1RC1LE_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RF1RE_1RB0LB_0RA0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD1RC_0LF1LE_1LB0RB_0LA0LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_07 : ~halts (TM_from_str "1RB---_0LC1LD_1LD1LB_0RE1LC_0RA1RF_0RE1RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RD1RB_0LE1RC_0LA1LF_0LE1LG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_08 : ~halts (TM_from_str "1RB---_0LC1LE_1LD1RC_0RB0LB_1RF0LF_1RF0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1RD1LC_0LB0RB_1LF0RF_1LF0LG_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_09 : ~halts (TM_from_str "1RB---_0LC1LG_1RD1LC_1RF0LE_1RA1LB_1RG1RD_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LD1RC_1LF0RE_1LA1RB_1LG1LD_0LE0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_10 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0RC_1LE0LC_1RF0LD_1RA0RG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD0LC_1RE0RC_1LF0RD_1LA0LG_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_11 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RF_0LE0LF_1RE1RC_1RA0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LF_0RE0RF_1LE1LC_1LA0RG_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RF_1LE0LC_1RF0LD_1RG0RE_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0LF_1RE0RC_1LF0RD_1LG0LE_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_13 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LD_0LE0RB_1LF1LD_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RD_0RE0LB_1RF1RD_0LG0RC_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_0RE0RB_1LF1LG_1LB1LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_0LE0LB_1RF1RG_1RB1RF_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_15 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LF_1RE1RA_1LC0RG_0LE1LB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RF_1LE1LA_1RC0LG_0RE1RB_1RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_16 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1RF0LG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1LF0RG_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_17 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_1RB0LF_1LC0LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1RE0LB_1LB0RF_1RC0RG_0RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_18 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RA_1LE1RF_1RD0LF_1RC0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LA_1RE1LF_1LD0RF_1LC0RG_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2100_19 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LE0LA_0LG1LF_0LD0LG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RE0RA_0RG1RF_0RD0RG_1LB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_20 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LC_1RE0LG_0RB0RF_0LC1RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RC_1LE0RG_0LB0LF_0RC1LA_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_21 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LB_1LE0LE_1LA1LF_0LE0LG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RB_1RE0RE_1RA1RF_0RE0RG_1LB0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2100_22 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RG_1LE1RA_0LF1LE_1LA1LG_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LG_1RE1LA_0RF1RE_1RA1RG_1LG0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_23 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RE_1RE0RA_1LF0LB_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LE_1LE0LA_1RF0RB_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2100_24 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_0LB0LE_1RA1LG_0LA0LE_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_0RB0RE_1LA1RG_0RA0RE_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
