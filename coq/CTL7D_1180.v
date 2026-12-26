(* CTL7D_1180.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1180) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_0RE0LA_0RA1RE_0LB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_0LE0RA_0LA1LE_0RB0RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_0RE0LA_0RA1RE_0LB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_0LE0RA_0LA1LE_0RB0RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LF1LD_0RB---_1LB0RA_1RE0LG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RF1RD_0LB---_1RB0LA_1LE0RG_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RA1LD_1LA1RB_1LB0RD_0LD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1LA1RD_1RA1LB_1RB0LD_0RD1RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_04 : ~halts (TM_from_str "1RB1LF_0LC0RF_---1LD_1LE1LC_1RB0LA_1RG1LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_---1RD_1RE1RC_1LB0RA_1LG1RE_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_05 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LE0LD_1LC0RD_1LA1LG_1RD1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0RE0RD_1RC0LD_1RA1RG_1LD1RB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_06 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LE1LD_1RC1RD_---1LA_1RB0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0RE1RD_1LC1LD_---1RA_1LB0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_07 : ~halts (TM_from_str "1RB1LF_0LC0RF_0RC0LD_1LE---_1LA1LB_1RG0RE_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0LC0RD_1RE---_1RA1RB_1LG0LE_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_08 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LD1RC_1RE1LB_1LG0RA_0RE0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_1RD1LC_1LE1RB_1RG0LA_0LE0RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_09 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LE1RD_0RE0LE_1RC0LF_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_1RE1LD_0LE0RE_1LC0RF_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_10 : ~halts (TM_from_str "1RB1LF_0LC0RF_1RD1LC_0LC0LE_---1LA_1RG1LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_1LD1RC_0RC0RE_---1RA_1LG1RD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_11 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LD1LC_1LE1LC_1RA0RD_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_0RD1RC_1RE1RC_1LA0LD_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_12 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LD1LC_1LE1RD_1RA0LC_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_0RD1RC_1RE1LD_1LA0RC_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_13 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1RC_1RA0LE_0LC1LE_---1LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD1LC_1LA0RE_0RC1RE_---1RA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_0LC1LD_1RA0RC_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1RD_0RC1RD_1LA0LC_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_15 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_1LE0LC_0RF1RA_---1RE_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1RD_1RE0RC_0LF1LA_---1LE_1RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_16 : ~halts (TM_from_str "1RB1LF_0LC0RG_1RA0LD_0LE1LD_1LC1RE_---1LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1LA0RD_0RE1RD_1RC1LE_---1RA_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_17 : ~halts (TM_from_str "1RB1LF_0LC1LA_---1LD_1RE1LD_1LB0RD_1LE0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RA_---1RD_1LE1RD_1RB0LD_1RE0RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_18 : ~halts (TM_from_str "1RB1LF_0LC1LA_0LE0RD_1LB1RD_1RF0RB_0RG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RA_0RE0LD_1RB1LD_1LF0LB_0LG0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_19 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LC_0RE1RD_1LB1RE_1LG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RA_1LD1RC_0LE1LD_1RB1LE_1RG0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_20 : ~halts (TM_from_str "1RB1LF_0LC1LC_0LD1LC_1RE0LE_1RA0LF_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0RD1RC_1LE0RE_1LA0RF_---0LG_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_21 : ~halts (TM_from_str "1RB1LF_0LC1LC_0LD1LC_1RE0LE_1RA1LG_---0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0RD1RC_1LE0RE_1LA1RG_---0LG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_22 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RD1RC_1LE1RC_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0LD1LC_1RE1LC_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_23 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC1RD_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC1LD_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1180_24 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LD1LC_1RB0LA_0RD1RE_---1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RE_1RD1RC_1LB0RA_0LD1LE_---1RG_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
