(* CTL7D_3194.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3194) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1RC_1RB0LD_0RD1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1LC_1LB0RD_0LD1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LB_1LA0LA_0LE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RB_1RA0RA_0RE0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_02 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0LC_0LE0LB_1LA0RD_1LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD0RC_0RE0RB_1RA0LD_1RB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LB1RD_0LE1LD_0RA0LG_1RC0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RB1LD_0RE1RD_0LA0RG_1LC0RE_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0LE0LB_1RA1LG_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0RE0RB_1LA1RG_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1LD_1LE0LG_1RB0LC_1RA1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1RD_1RE0RG_1LB0RC_1LA1LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RA1RD_1RF0LE_0LD1LD_1RC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LA1LD_1LF0RE_0RD1RD_1LC0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0LE1LD_1RF1LG_1RA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0RE1RD_1LF1RG_1LA0RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LC_0LC0LB_0RD---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1RD_0LE0RC_0RC0RB_0LD---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_10 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_0LE1LD_1RE1RA_0RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LE_0RE1RD_1LE1LA_0LG0RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1LE0LB_0RF1LD_1LD1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB---_1RE0RB_0LF1RD_1RD1LG_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RD_1RA1LE_0LB1LB_0RE0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LD_1LA1RE_0RB1RB_0LE0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_13 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RD_1LE1RA_1LB---_1LG0LB_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD1LD_1RE1LA_1RB---_1RG0RB_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_14 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LA_1RA0LC_1LC1RA_1RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1RA_1LA0RC_1RC1LA_1LG1RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_15 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0LD_1RE1LC_0RB1RA_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0RD_1LE1RC_0LB1LA_0LD1LG_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_16 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_0LE0RB_0LA1LE_0LE0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_0RE0LB_0RA1RE_0RE0LG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_17 : ~halts (TM_from_str "1RB0RG_0LB0RC_1LD1RA_1LE0LC_1RF0LD_1LB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0LC_1RD1LA_1RE0RC_1LF0RD_1RB0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_18 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE0LD_0RC1LB_1RA1RF_1LC---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE0RD_0LC1RB_1LA1LF_1RC---_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_19 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LE1RB_0LB0LD_1RA---_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LF_1RE1LB_0RB0RD_1LA---_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_20 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LA_0LE---_0LF1LE_0RA1LD_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0RA_0RE---_0RF1RE_0LA1RD_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_21 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_22 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_23 : ~halts (TM_from_str "1RB0RG_0RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3194_24 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
