(* CTL7D_2488.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2488) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_00 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_1RC1RA_0LF0LE_1RG0LG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0RD_1LC1LA_0RF0RE_1LG0RG_1LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_01 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_0LE1RE_0RB1RB_1LG0LC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_0RE1LE_0LB1LB_1RG0RC_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_0LE1LE_1RF0LC_0LD0RA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG1RD_0RE1RE_1LF0RC_0RD0LA_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_03 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LA1LC_1RF1RE_1LG0LB_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RA1RC_1LF1LE_1RG0RB_1RA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_04 : ~halts (TM_from_str "1RB---_1LC1LD_1LE0RB_0RE0LA_0RF0LB_1RC1RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RE0LB_0LE0RA_0LF0RB_1LC1LG_0LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_05 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1RA0LB_1RF0LC_0RE0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1LA0RB_1LF0RC_0LE0LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2488_06 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LD_1RE0LF_1RF1RE_1LB0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD1RD_1LE0RF_1LF1LE_1RB0LG_0RA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_07 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF1LD_1RF1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0LD_0RG0LB_0RF1RD_1LF1RG_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_08 : ~halts (TM_from_str "1RB---_1LC1RE_1LE0LD_0LC0RG_1RF0RC_0RG1RB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RE0RD_0RC0LG_1LF0LC_0LG1LB_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1RC0LC_0RF0LB_1RG1RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1LC0RC_0LF0RB_1LG1LB_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RG0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LG0LA_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LF1RD_0RE0LE_1RA0RF_1RC0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RF1LD_0LE0RE_1LA0LF_1LC0RG_0LB0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1RE0LC_1RB1RA_0RG0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_1LE0RC_1LB1LA_0LG0LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_13 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LG0LD_1RE0LC_1RF0RB_1RE1RA_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RG0RD_1LE0RC_1LF0LB_1LE1LA_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_15 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RF1LC_1RF0RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LF1RC_1LF0LB_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_16 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1RC_1LE1RA_1RG0LF_1RE0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD1LC_1RE1LA_1LG0RF_1LE0RE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_17 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0LF_0LE1RF_1LB0RF_1RE0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0RF_0RE1LF_1RB0LF_1LE0RG_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_18 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_1RF0LB_0LD1LG_1RD0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LE_1LF0RB_0RD1RG_1LD0LA_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_19 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_1RF0LB_0LD1LG_1RD0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LF_1LF0RB_0RD1RG_1LD0LA_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_20 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RD_0LD0LF_1RD1LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LD_0RD0RF_1LD1RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_21 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LD_1LE1RG_0LF1LF_1RG0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RD_1RE1LG_0RF1RF_1LG0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_22 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1LE1RC_1LF0RB_1RA1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LD_1RE1LC_1RF0LB_1LA1RG_0RC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_23 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LF_0LE0LD_0LF0LG_1RF0RA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RF_0RE0RD_0RF0RG_1LF0LA_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2488_24 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1LE0RE_1RG0LB_1LB0LB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1RE0LE_1LG0RB_1RB0RB_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
