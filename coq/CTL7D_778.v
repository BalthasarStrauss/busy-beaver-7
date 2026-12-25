(* CTL7D_778.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 778) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0LE1RD_1RF0LC_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LC_0RE1LD_1LF0RC_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RE_1LE1LB_1LF1RG_0LA0RE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LE_1RE1RB_1RF1LG_0RA0LE_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_02 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RA_1LE1LF_0RC0LF_0LG1LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LA_1RE1RF_0LC0RF_0RG1RG_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_778_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RA_1LB1RF_0LG0RD_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1LE1LA_1RB1LF_0RG0LD_0RE0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_04 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LB1RA_1LB0LF_1LG1LE_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RB1LA_1RB0RF_1RG1RE_0LG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_05 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LB_1LE0RA_1RF1RB_0LC0RE_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1RB_1RE0LA_1LF1LB_0RC0LE_1RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RE_1LE0RA_1LF1RC_0LG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LE_1RE0LA_1RF1LC_0RG1RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_0RE1LA_1LF0LE_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LG_0LE1RA_1RF0RE_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RE_1LE0LD_0LF0LE_1RG1RA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LE_1RE0RD_0RF0RE_1LG1LA_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LE0LD_1LF1LG_0LA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RE0RD_1RF1RG_0RA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_10 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1RF0LE_1RB0LD_1RB1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1LF0RE_1LB0RD_1LB1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_11 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RA_1LE0LF_1RG0LD_1LD1LD_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LA_1RE0RF_1LG0RD_1RD1RD_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_12 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LE_1RB0LD_0RG1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RE_1LB0RD_0LG1RE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_778_13 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_0LE0LD_1LF1RB_1RB0RC_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LG_0RE0RD_1RF1LB_1LB0LC_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_0LF1LE_1RA0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_1RE0RD_0RF1RE_1LA0RF_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_15 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LE_1RF1LE_1RA1LC_1RG0RE_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RE_1LF1RE_1LA1RC_1LG0LE_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LE1LD_1RF1RB_1RA0LF_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1RE1RD_1LF1LB_1LA0RF_0LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_17 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LC_0LE0LF_0RD1LE_1LC1LA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RC_0RE0RF_0LD1RE_1RC1RA_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1LE1LB_1LF0LE_1RC1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RG_1RE1RB_1RF0RE_1LC1RF_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_19 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1LB_1RE0LC_0RA0RF_0LA1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD1RB_1LE0RC_0LA0LF_0RA1LG_1LD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_20 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_0RE0LB_0RG0LC_0LG1RD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_0LE0RB_0LG0RC_0RG1LD_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_21 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RG_1LA0RB_0LA0LF_1LB0LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LG_1RA0LB_0RA0RF_1RB0RE_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_22 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RC_0LE0LA_1LE0LF_0LA0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LC_0RE0RA_1RE0RF_0RA0RG_1RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_23 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RD_1RE0LD_0LF0RE_0LA1LB_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LD_1LE0RD_0RF0LE_0RA1RB_0LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_778_24 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0LB_1LE1LD_1RF0LE_1LC0RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0RB_1RE1RD_1LF0RE_1RC0LG_1RF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
