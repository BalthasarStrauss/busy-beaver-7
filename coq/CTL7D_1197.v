(* CTL7D_1197.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1197) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_00 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RB_1LE1LD_1LA1LF_1RD0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD1LB_1RE1RD_1RA1RF_1LD0RG_1RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_1LE0RD_0LE1LF_1LG1RD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_1RE0LD_0RE1RF_1RG1LD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_02 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LE0LD_0RF0LC_1RF1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_0RE0RD_0LF0RC_1LF1LG_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1197_03 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_1LE0LD_1RF0LD_0LF1LB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_1RE0RD_1LF0RD_0RF1RB_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_04 : ~halts (TM_from_str "1RB---_1LB0RC_0LA1RD_0RE1RB_1LF1RC_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RA1LD_0LE1LB_1RF1LC_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_05 : ~halts (TM_from_str "1RB---_1LB1RC_1LG0RD_1RE0LF_0RB1RA_1LD0LD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RG0LD_1LE0RF_0LB1LA_1RD0RD_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_06 : ~halts (TM_from_str "1RB---_1LB1RC_1RD1LC_0RA0LE_0RF1LF_0RB0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD1RC_0LA0RE_0LF1RF_0LB0RG_1LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_0RG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_0LG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_08 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_0RB0RD_1LE1LF_1LG0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_0LB0LD_1RE1RF_1RG0RF_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LB_1RE0LC_0RD1RF_1LF0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RB_1LE0RC_0LD1LF_1RF0LG_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LC_0RA0LE_1RF0LB_0RG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RC_0LA0RE_1LF0RB_0LG---_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_1RG0LE_1LE1LF_1RE0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_1LG0RE_1RE1RF_1LE0RC_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RG1RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LG1LF_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LD_0LE0LC_1RF0RG_0RG1RA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RD_0RE0RC_1LF0LG_0LG1LA_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LG_0LD0RF_0RA1RE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RG_0RD0LF_0LA1LE_1RC0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_15 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1RF_0RD0RD_0LG0LF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1LF_0LD0LD_0RG0RF_1LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_16 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0RD_0LA1LE_0LF1LE_1RG0LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0LD_0RA1RE_0RF1RE_1LG0RG_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_17 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0LD_0LE1LD_0LF0LC_1RF0LG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RA0RD_0RE1RD_0RF0RC_1LF0RG_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RD1LA_0LG1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LD1RA_0RG1LB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE0LB_0LF0LG_0RA0LF_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE0RB_0RF0RG_0LA0RF_0RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_20 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_0LF1RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_0RF1LG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_21 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_0RA---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_0LA---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_22 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0LD_0LE0LB_1RA0LC_1RA1LE_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF0RD_0RE0RB_1LA0RC_1LA1RE_0LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_23 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1RD0LE_0RC0LF_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_1LD0RE_0LC0RF_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1197_24 : ~halts (TM_from_str "1RB---_1LC0RG_1RA1LD_1RE0LC_0RF0LF_0LB1RA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LA1RD_1LE0RC_0LF0RF_0RB1LA_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
