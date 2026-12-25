(* CTL7D_423.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 423) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0LF1LE_1LG0LA_0RG0LD_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LC_0RF1RE_1RG0RA_0LG0RD_1LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LE_1RF0LC_1RB1RB_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RE_1LF0RC_1LB1LB_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LE_1RF0LC_1RB1RB_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RE_1LF0RC_1LB1LB_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_03 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LE_1LC0RA_0LF0LC_0LG1RD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0RE_1RC0LA_0RF0RC_0RG1LD_1LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_04 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_0LA1LF_1LG0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RC1LD_1RB0LD_0RA1RF_1RG0RG_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_05 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RA0RG_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_0RF0RB_1LA0LG_1LG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RG1LB_0LF0LB_1RA1RC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LG1RB_0RF0RB_1LA1LC_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_1RE1LE_1RF0LD_1RG0LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LE_1LE1RE_1LF0RD_1LG0RE_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_423_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_1RE0LD_1LB1RA_1RG0RE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LF_1LE0RD_1RB1LA_1LG0LE_0LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_09 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_1RF0LE_1RG0LC_1RB0RE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_1LF0RE_1LG0RC_1LB0LE_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_10 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1LC1LE_0LF0LB_1RF0RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_1RC1RE_0RF0RB_1LF0LC_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_11 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LB_1LB0RG_0RD1LF_0LA0LF_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RB_1RB0LG_0LD1RF_0RA0RF_1RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_12 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG0LD_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG0RD_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RF_0RE0LG_1LF0LB_1LB0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LF_0LE0RG_1RF0RB_1RB0RD_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RG_0LB0LF_1LE1RE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LG_0RB0RF_1RE1LE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_15 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LC_1RE0LG_1RF0RE_1LG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RC_1LE0RG_1LF0LE_1RG1LA_1RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_16 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RB_1LE1RG_0LF1LF_1RG0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LB_1RE1LG_0RF1RF_1LG0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_17 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RG_1LE1RC_0LB0LA_0LG0LE_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LG_1RE1LC_0RB0RA_0RG0RE_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_18 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_19 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RD_1RG1LE_1RC0LF_0LG0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LD_1LG1RE_1LC0RF_0RG0RB_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_20 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RD_1RG1LE_1RC0LF_0LG0LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LD_1LG1RE_1LC0RF_0RG0RE_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_21 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LG_0LE0LD_0LF0LG_1RF0RA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RG_0RE0RD_0RF0RG_1LF0LA_1LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_22 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_0RE1RA_0LF1RF_1LB0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_0LE1LA_0RF1LF_1RB0RG_0RC1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_23 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LC_1RE0RC_1LF1RG_1LB0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RC_1LE0LC_1RF1LG_1RB0RF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_423_24 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RF_1RE0RA_1LB0RB_0RG0LB_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LF_1LE0LA_1RB0LB_0LG0RB_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
