(* CTL7D_5482.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5482) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_00 : ~halts (TM_from_str "1RB0LC_1LC0LG_0RD0LB_0RF1RE_1LA0RC_1LG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0LD0RB_0LF1LE_1RA0LC_1RG1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LG1LD_1RE1RF_1LA1RA_---0RD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RG1RD_1LE1LF_1RA1LA_---0LD_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_---0LD_1LE1LF_0LF0RB_0RG0LA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_---0RD_1RE1RF_0RF0LB_0LG0RA_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_0RA---_0LG1LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_1RE1RF_0LA---_0RG1RA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_0RD---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_1RE1RF_0LD---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LG_0RF---_0RB0LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE0RG_0LF---_0LB0RF_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_0RE---_1RF0LE_1RG0RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RA_0LE---_1LF0RE_1LG0LD_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LB1RD_1RG0RB_1LF1RF_---1LG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RB1LD_1LG0LB_1RF1LF_---1RG_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RB0LD_1LA1RD_1RF1RB_0LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LB0RD_1RA1LD_1LF1LB_0RD0LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RC0LD_1RE1LA_1LB1RG_1RE1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LC0RD_1LE1RA_1RB1LG_1LE1LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1LE1LD_0RF0LF_0LA0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LE_1RE1RD_0LF0RF_0RA0LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_11 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1LF_1LA1RE_1RB1RD_---0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD1RF_1RA1LE_1LB1LD_---0RG_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_12 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LG_0LF---_0LA1LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1RC_1RE1RG_0RF---_0RA1RD_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0RA_0LE---_1LB0LG_1RC1LE_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD0LA_0RE---_1RB0RG_1LC1RE_0LG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE0LE_0LA0LD_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE0RE_0RA0RD_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_15 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_1LF1LC_0LB---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LA1RA_0RG1RE_1RF1RC_0RB---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_16 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RB_---1LE_1LF1LG_1LG1RC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RA0LB_---1RE_1RF1RG_1RG1LC_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_17 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1LA_1LE0RC_0LF0RA_0RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1RA_1RE0LC_0RF0LA_0LA1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_18 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RB_1LE0RC_0LF0RA_0RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1LB_1RE0LC_0RF0LA_0LA1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_19 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1LA_1RD1LE_1LF0LE_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1RA_1LD1RE_1RF0RE_0LB0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_20 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RC_1RE1LE_1LC0LF_0LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LC_1LE1RE_1RC0RF_0RG0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_21 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LA0LB_1LE1RA_---1LF_1LG1RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RA0RB_1RE1LA_---1RF_1RG1LA_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RA0LB_1LE1RA_---1LF_1LG1RG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LA0RB_1RE1LA_---1RF_1RG1LG_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_23 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RC0RD_---1RE_1LF0RE_1LG1LA_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LC0LD_---1LE_1RF0LE_1RG1RA_0RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5482_24 : ~halts (TM_from_str "1RB0LD_1LC1LB_1LF1RA_1LG1RE_1RC0RD_1RD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1RF1LA_1RG1LE_1LC0LD_1LD0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
