(* CTL7D_3863.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3863) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD1RG_1LE1RB_0LB---_1LG1LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD1LG_1RE1LB_0RB---_1RG1RE_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LD1LA_1RD1RE_1LB0RE_0LC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0RD1RA_1LD1LE_1RB0LE_0RC0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1LC_1LB0RC_1LA1LB_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1RC_1RB0LC_1RA1RB_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RA_0RC1LE_0LG1LC_0RE1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LA_0LC1RE_0RG1RC_0LE1RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RD_1RG1LE_1RG0RB_1RB0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LD_1LG1RE_1LG0LB_1LB0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0LG_1LA1LE_0RB1LC_---0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0RG_1RA1RE_0LB1RC_---0RD_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LC_0LF0LE_---1LD_1RG1LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RC_0RF0RE_---1RD_1LG1RF_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1LE_0LA1LC_0LB0RF_1LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1RE_0RA1RC_0RB0LF_1RC1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1RD_---0RE_1LF1RB_1LA0LA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1LD_---0LE_1RF1LB_1RA0RA_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_0RA0LE_---0LC_1LA1LF_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LA_0LA0RE_---0RC_1RA1RF_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_10 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD---_1RE1RA_0LD1RF_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD---_1LE1LA_0RD1LF_1RG0LD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_11 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_1LC0LE_0RF1LC_1LA1RF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_1RC0RE_0LF1RC_1RA1LF_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_---0LD_0RE1LA_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---0RD_0LE1RA_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_1LA1LC_1RF1LA_1LG1RF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_---1RD_1RA1RC_1LF1RA_1RG1LF_1RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_14 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_0RB0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_0LB0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_15 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LG1LD_1RE0RA_1LF1RD_---1LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1RG1RD_1LE0LA_1RF1LD_---1RD_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_16 : ~halts (TM_from_str "1RB0LG_0LC1RG_0RE1RD_0RC---_1RF1RA_1LG1LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LG_0LE1LD_0LC---_1LF1LA_1RG1RA_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_17 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0LE1LF_1LF1LB_0LA0RA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0RE1RF_1RF1RB_0RA0LA_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_18 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RE_1LE0LA_1RF1LD_1RG0RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LE_1RE0RA_1LF1RD_1LG0LD_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_19 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_1LE1LD_0RB0LF_1LD---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_1RE1RD_0LB0RF_1RD---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_20 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD0RF_1LE0LA_1LE1LC_0RD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD0LF_1RE0RA_1RE1RC_0LD1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_21 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RE_0LB---_1RF0RE_0LA0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LE_0RB---_1LF0LE_0RA0LA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_22 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD1RA_0RE1LG_1RF0RA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD1LA_0LE1RG_1LF0LA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_23 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RA_0RF1RE_---0RF_1LB1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD1LA_0LF1LE_---0LF_1RB1LC_0LA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3863_24 : ~halts (TM_from_str "1RB0LG_1LC---_1LE0RD_1RC1LD_0RG1LF_1LA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RE0LD_1LC1RD_0LG1RF_1RA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
