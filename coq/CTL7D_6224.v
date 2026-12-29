(* CTL7D_6224.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6224) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_00 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1RD_1LE1RD_1LA1LF_0RD0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_0LF1LD_1RE1LD_1RA1RF_0LD0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_01 : ~halts (TM_from_str "1RB---_0LC1LD_0LD1LD_0RE0LF_1LF1RE_1RG1LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_0RD1RD_0LE0RF_1RF1LE_1LG1RB_0LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RE_1RE0LB_1LB1RG_1RG1LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LE_1LE0RB_1RB1LG_1LG1RD_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE0RB_0LC1LA_1RG0LD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE0LB_0RC1RA_1LG0RD_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1LG_0LE0LA_1LC0RF_1RG1LA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1RG_0RE0RA_1RC0LF_1LG1RA_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_05 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_1LE0RA_1LF0LD_1RE0LE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_1RE0LA_1RF0RD_1LE0RE_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1LE1LD_1LF0RA_1LG1LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LC_1RE1RD_1RF0LA_1RG1RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_07 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_0RB0LF_1RG0RF_1LE0RA_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1RD_0LB0RF_1LG0LF_1RE0LA_0RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LG1LD_0RE1LB_0LG0RF_0RD1RF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RG1RD_0LE1RB_0RG0LF_0LD1LF_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_09 : ~halts (TM_from_str "1RB---_1LC0RB_0RD1LA_1LE1RD_1RF1LF_0RD1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LD1RA_1RE1LD_1LF1RF_0LD1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RD_0RE0RB_1LG0RF_0LG0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LD_0LE0LB_1RG0LF_0RG0LG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_11 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB1LD_1LF0RG_0LC0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB1RD_1RF0LG_0RC0LG_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_12 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1LA_0LG1RC_0RF0RE_1LD1LB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1RA_0RG1LC_0LF0LE_1RD1RB_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LD---_1LD0RE_0RG1LF_0LF1RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD---_1RD0LE_0LG1RF_0RF1LA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RE_1LE1RB_1RG0LF_0RA1LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LE_1RE1LB_1LG0RF_0LA1RD_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_15 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1RG_1RD0LB_0RF1LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LE_1RB1LG_1LD0RB_0LF1RE_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_16 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RB_1LE0RF_0RB0LF_0LE0LG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LB_1RE0LF_0LB0RF_0RE0RG_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_17 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LG_0RE0LG_0LF1RA_1LF0LE_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1RG_0LE0RG_0RF1LA_1RF0RE_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_18 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RF_0RE0RB_1RF1LC_1LC1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LF_0LE0LB_1LF1RC_1RC1RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_19 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_0RE0LA_1LF0RC_1LG0RC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RF_0LE0RA_1RF0LC_1RG0LC_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_20 : ~halts (TM_from_str "1RB---_1RC1LF_1LD---_1LD0LE_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD---_1RD0RE_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_21 : ~halts (TM_from_str "1RB0LB_0RC1LA_0RD---_0RE1RG_1LF0LA_0LE---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_0LD---_0LE1LG_1RF0RA_0RE---_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_22 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD1RA_1LE0RD_1LF0RD_0LE0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD1LA_1RE0LD_1RF0LD_0RE0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RD1LE_1LG1RB_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0LE1LF_0LD1RE_1RG1LB_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6224_24 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD0RA_0LA1RE_0RF0RE_1RG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD0LA_0RA1LE_0LF0LE_1LG0RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
