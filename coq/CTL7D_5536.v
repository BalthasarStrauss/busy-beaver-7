(* CTL7D_5536.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5536) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LB1RD_1LG0RE_0RB---_0RD1LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RB1LD_1RG0LE_0LB---_0LD1RC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_01 : ~halts (TM_from_str "1RB---_1LC0RF_0RB1LD_1RE0LC_1RA0LE_1RG0LE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LB1RD_1LE0RC_1LA0RE_1LG0RE_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LA_0LD0RF_1LB1RF_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RA_0RD0LF_1RB1LF_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_03 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_0LC0LG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE1RF_0LA1LE_0RC0RG_1LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_04 : ~halts (TM_from_str "1RB---_1LC1LF_0RF0LD_0LE0LC_0RC1LD_0LG1RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0LF0RD_0RE0RC_0LC1RD_0RG1LF_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_0RE1LD_1LB1LE_1RA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_0LE1RD_1RB1RE_1LA0LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1LD_1LE0LC_0RB1LB_1RF0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF1RD_1RE0RC_0LB1RB_1LF0LG_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_07 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_0LE0RC_0RA0LG_1RA1RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB1RD_0RE0LC_0LA0RG_1LA1LE_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_08 : ~halts (TM_from_str "1RB---_1LC1RF_0RF1LD_0LE0RC_0RA0LG_1RA1RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF1RD_0RE0LC_0LA0RG_1LA1LE_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_09 : ~halts (TM_from_str "1RB---_1LC1RF_0RG1LD_0LE0LF_1RA0LC_1RB0RB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LG1RD_0RE0RF_1LA0RC_1LB0LB_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LB1LA_0RF1LB_1LE0RG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_0RB1RA_0LF1RB_1RE0LG_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_11 : ~halts (TM_from_str "1RB---_1RC---_0RD1RG_0LE0LD_1LF0RA_0RE1LD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_0LD1LG_0RE0RD_1RF0LA_0LE1RD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_0RC0LE_0LD0LF_1LB0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_0LC0RE_0RD0RF_1RB0LG_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_13 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_0RD1LB_0RB0LG_1RC1RA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LF_0LD1RB_0LB0RG_1LC1LA_1LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_14 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LG_1RE0LA_1LF0LB_0LA1LE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RG_1LE0RA_1RF0RB_0RA1RE_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_15 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE1LD_0LF0RC_0LA0LD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE1RD_0RF0LC_0RA0RD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_1LG0LE_1RA0LF_1RG0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_1RG0RE_1LA0RF_1LG0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_17 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LC_1LE0RG_0LE1LF_1RA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1RC_1RE0LG_0RE1RF_1LA0RF_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_18 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RB_1LD1LE_1LF1LA_1LG0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD0LB_1RD1RE_1RF1RA_1RG0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_19 : ~halts (TM_from_str "1RB---_1RC0RE_0RD---_1LE0RB_1LF0RD_1LD0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD---_1RE0LB_1RF0LD_1RD0RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_20 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0RC1LE_1LF0LB_0LG1RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0LC1RE_1RF0RB_0RG1LD_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_21 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RG_0LB0RD_1LF0LE_0RG0LC_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LG_0RB0LD_1RF0RE_0LG0RC_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_22 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RC_1LE0LE_1RB1LF_0RG0LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LC_1RE0RE_1LB1RF_0LG0RD_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_23 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LE1RD_0RB1RE_1RC0LA_0RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RE1LD_0LB1LE_1LC0RA_0LG---_1RE0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5536_24 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD0RE_1LE0RB_1LF1RD_0LE1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD0LE_1RE0LB_1RF1LD_0RE1RG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
