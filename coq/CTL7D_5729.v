(* CTL7D_5729.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5729) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_01 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RC_1LF0RA_0LA---_1LG0LB_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LC_1RF0LA_0RA---_1RG0RB_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_02 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LA1RD_1RE1RC_0RC0RG_1LE0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RA1LD_1LE1LC_0LC0LG_1RE0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD---_1LE1RB_0LA0LE_0RB0LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD---_1RE1LB_0RA0RE_0LB0RG_0RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_04 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0LG_0LD1RA_0LF---_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD0RG_0RD1LA_0RF---_0LB0LF_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_05 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RB_1LC1RE_1LA---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD0LB_1RC1LE_1RA---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1RD_1LE---_0LE1RA_1RG0RB_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1LD_1RE---_0RE1LA_1LG0LB_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0LA_1LE1LC_1LG1RA_---0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0RA_1RE1RC_1RG1LA_---0RD_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_08 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1LE_1LE---_0LE1RA_1LA0RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1RE_1RE---_0RE1LA_1RA0LG_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_09 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD0LC_1LE---_0LE1RA_1LA1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD0RC_1RE---_0RE1LA_1RA1RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_10 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD1RB_1RE1RC_1LA---_0LE0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_0LD1LB_1LE1LC_1RA---_0RE0RG_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RG_1RE0LC_1LC1RF_1LA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LG_1LE0RC_1RC1LF_1RA0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1RB_1LE1LA_0LC1RA_---1LG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1LB_1RE1RA_0RC1LA_---1RG_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1RC1LA_1RB0LC_0RG0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1LC1RA_1LB0RC_0LG0RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD1LA_1LE0RB_1LG1RA_---0LA_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD1RA_1RE0LB_1RG1LA_---0RA_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_15 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LG_1RE1RB_0LA1LE_---0RE_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RG_1LE1LB_0RA1RE_---0LE_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_16 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LD_1LE1RA_0LA0RB_---1LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RD_1RE1LA_0RA0LB_---1RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1LA_1LE1LC_0LE0RA_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1RA_1RE1RC_0RE0LA_1RG1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1RD_---0RE_1LF0LA_1LE1RB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD1LD_---0LE_1RF0RA_1RE1LB_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_19 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RE_1RE---_1LA0RG_0LF1RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0LE_1LE---_1RA0LG_0RF1LB_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_20 : ~halts (TM_from_str "1RB1LF_1RC1RA_0LD0RB_0RC1RE_1LA1RA_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_0RD0LB_0LC1LE_1RA1LA_---0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_21 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD---_1LA1LD_1RB0RA_0LG0LE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD---_1RA1RD_1LB0LA_0RG0RE_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_22 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1LC_0LF1LE_---0LD_0RG1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1RC_0RF1RE_---0RD_0LG1RF_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_23 : ~halts (TM_from_str "1RB1LG_0LC0RA_0RF1LD_0LE1LE_1LF1RE_1LA0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_0LF1RD_0RE1RE_1RF1LE_1RA0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5729_24 : ~halts (TM_from_str "1RB1LG_0LC1RA_0LE1LD_0LB0LF_1RF---_0RF1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0RE1RD_0RB0RF_1LF---_0LF1RA_0LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
