(* CTL7D_5849.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5849) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_00 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD---_1RE0RF_0LE1LB_1LA0RC_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD---_1LE0LF_0RE1RB_1RA0LC_0RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RB_---1LE_1LF1LE_1RG0LA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LB_---1RE_1RF1RE_1LG0RA_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1LG0LE_1RA1LF_0LD0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1RG0RE_1LA1RF_0RD0RB_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_03 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LF_0RE1RD_1LB1LF_1RA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RF_0LE1LD_1RB1RF_1LA1RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0LE0LD_1LA0LA_0RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LA_0RE0RD_1RA0RA_0LB---_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_05 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD1RF_---1LE_1LB1RB_1RG0LC_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD1LF_---1RE_1RB1LB_1LG0RC_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_06 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1RA_0LE0LF_0RE1LB_0LE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD1LA_0RE0RF_0LE1RB_0RE0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_07 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1LB1LE_---1LF_1LA0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1RB1RE_---1RF_1RA0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RA_0LE0LF_---1LF_1LB1LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LA_0RE0RF_---1RF_1RB1RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD0RF_1LE1LD_1LB1RA_---1RE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD0LF_1RE1RD_1RB1LA_---1LE_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_10 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE0RD_1RC0RG_1LF0LB_0RA---_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_1RE0LD_1LC0LG_1RF0RB_0LA---_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LB_1LE1LB_0RA---_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RB_1RE1RB_0LA---_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1LD_0LB1LG_1LA0LC_1LC1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RE1RD_0RB1RG_1RA0RC_1RC1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_13 : ~halts (TM_from_str "1RB0RA_0LC1LG_0RE1LD_1RE0LF_1LF0RC_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RG_0LE1RD_1LE0RF_1RF0LC_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LA1LD_0LC0LE_0RF0LF_1LG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RA1RD_0RC0RE_0LF0RF_1RG1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_15 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LF1RD_0LB1LA_1RC---_1LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_1RF1LD_0RB1RA_1LC---_1RA0RG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_16 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RA_0LE0LD_0RB0LF_1RA0LG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1RD1LA_0RE0RD_0LB0RF_1LA0RG_1LC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_17 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LC_1LE1LD_1LG0LF_0LE---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_0RD1RC_1RE1RD_1RG0RF_0RE---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_18 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0RC_1LE1LA_1LG1LF_0LA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD0LC_1RE1RA_1RG1RF_0RA0RF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_19 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0LG_1LE---_0RA1RF_0LB0LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0RG_1RE---_0LA1LF_0RB0RF_1LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_20 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0RE_1LB1LF_0LA1RE_---1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0LE_1RB1RF_0RA1LE_---1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_21 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD1LG_1LE---_0RA1RF_0LB0LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD1RG_1RE---_0LA1LF_0RB0RF_1LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RE---_1LA0LB_0LE0LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1RF1RD_0LE---_1RA0RB_0RE0RC_1LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_0RB1RG_0LC0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_0LB1LG_0RC0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5849_24 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LB_0LC1LG_1RA---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RB_0RC1RG_1LA---_0RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
