(* CTL7D_5867.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5867) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_00 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF0LC_0LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF0RC_0RG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_01 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LE_1LC0RD_0RF0LA_0RB1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RE_1RC0LD_0LF0RA_0LB1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_02 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD0LE_0RE0RC_1LF1RA_1LE1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD0RE_0LE0LC_1RF1LA_1RE1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_03 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD1LA_1LC0RE_0RF---_1LF0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD1RA_1RC0LE_0LF---_1RF0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE1LA_0RF0LC_0RF0RA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_1RE1RA_0LF0RC_0LF0LA_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0LA0RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RG0LD_0LE---_0RF1LA_0RA0LC_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LG0RD_0RE---_0LF1RA_0LA0RC_0RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RC0LD_0RA1LE_---0LF_1RA1LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LC0RD_0LA1RE_---0RF_1LA1RA_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LF0LD_1LE0LA_0RB---_1LA0RF_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RF0RD_1RE0RA_0LB---_1RA0LF_1LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_09 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LA_1RE0RC_0RF1RC_1LF1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RA_1LE0LC_0LF1LC_1RF1LA_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_10 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RB_0LE0LD_1RE0LF_0RF0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LB_0RE0RD_1LE0RF_0LF0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_11 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RB_0LE1LF_---1LB_1LA1RB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD0LB_0RE1RF_---1RB_1RA1LB_0RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_12 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB0LA_1LE0LA_1LF---_1RA0LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0RB0RA_1RE0RA_1RF---_1LA0RA_1RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_13 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD0LD_1RE1LD_0LF1RA_---1LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0LD0RD_1LE1RD_0RF1LA_---1RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_14 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD1LC_1RE1LD_1LF1RA_---1LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0LD1RC_1LE1RD_1RF1LA_---1RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_15 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RA_1LF0RB_1RD0LD_0RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LA_1RF0LB_1LD0RD_0LB0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_16 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LF_---1RE_1LA1LE_1RB1LA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RF_---1LE_1RA1RE_1LB1RA_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_17 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RA_1RE1LD_0RG1RF_---0LB_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LA_1LE1RD_0LG1LF_---0RB_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1LB1LE_---1LF_1LB0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1RB1RE_---1RF_1RB0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1RD1LE_---0LF_1RB1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1LD1RE_---0RF_1LB1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD---_1LE1RD_0RB1LF_0RD1LA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD---_1RE1LD_0LB1RF_0LD1RA_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_21 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE0RD_1RC1RF_0RA0LB_0LB0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_1RE0LD_1LC1LF_0LA0RB_0RB0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LC0RF_1LA1LG_1LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RE1RD_0RC0LF_1RA1RG_1RC0RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_23 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RA_1LE1LA_1RG0LF_1LC---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD0LA_1RE1RA_1LG0RF_1RC---_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5867_24 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1RA_0LE---_1RA1LF_1LB0RC_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD1LA_0RE---_1LA1RF_1RB0LC_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
