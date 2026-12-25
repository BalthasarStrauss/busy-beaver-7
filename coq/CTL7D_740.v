(* CTL7D_740.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 740) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_00 : ~halts (TM_from_str "1RB0RF_1LC---_0LE0LD_1LB0LC_1LF0RG_1RA1LC_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE0RD_1RB0RC_1RF0LG_1LA1RC_0LG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LB_0RE1RD_1LF1RE_0LA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD0RB_0LE1LD_1RF1LE_0RA0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1RG_0LC0LE_0RD---_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE1LG_0RC0RE_0LD---_0LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_0LC0RF_1LA---_0RG0LD_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_0RC0LF_1RA---_0LG0RD_1LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LF_1RA0LA_1RG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RF_1LA0RA_1LG0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LB---_0LF0LB_1RG0LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RB---_0RF0RB_1LG0RC_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE1LG_0LF1RB_1LD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE1RG_0RF1LB_1RD1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LD_1LC0LE_0LG1LA_1LA1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD1RD_1RC0RE_0RG1RA_1RA1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LD_1LC0LE_0LG1RF_1LA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD1RD_1RC0RE_0RG1LF_1RA0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE0RD_1LA1LD_1RF1LG_1LD0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE0LD_1RA1RD_1LF1RG_1RD0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD0LC_0LE1LG_1RF---_1RA0RG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD0RC_0RE1RG_1LF---_1LA0LG_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LA_---1RC_1LF1LB_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RA_---1LC_1RF1RB_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA0LG_1LF1RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RA1RG_1LA0RG_1RF1LA_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LF0LD_1LA---_0RB0RG_0RG1LB_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RF0RD_1RA---_0LB0LG_0LG1RB_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_1RD0LF_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_1LD0RF_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_15 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LB_---1RE_1LF0RA_1LB1LC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD1RB_---1LE_1RF0LA_1RB1RC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_16 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LD0LB_1RE0LC_1RA0RD_0RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RD0RB_1LE0RC_1LA0LD_0LB1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_17 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LG0RB_0LE0RE_1RF0LB_1RA---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RG0LB_0RE0LE_1LF0RB_1LA---_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_18 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1RA1RB_1LG0LA_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_1LA1LB_1RG0RA_1LA0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_19 : ~halts (TM_from_str "1RB0RF_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LB1LD_0LE1LD_0RA0LG_1RC0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RB1RD_0RE1RD_0LA0RG_1LC0RE_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LD_0LF0LA_1RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RD_0RF0RA_1LA0RG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_1RB---_1RA0LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_1LB---_1LA0RF_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LC_0LE0RE_0RA0LC_0RG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RC_0RE0LE_0LA0RC_0LG0RE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_740_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LC_0LE1LG_0RA0LC_0RD1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RC_0RE1RG_0LA0RC_0LD1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
