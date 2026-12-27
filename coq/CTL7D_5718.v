(* CTL7D_5718.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5718) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_00 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LC1RD_1RE1RD_0RB0RE_1LA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0RC1LD_1LE1LD_0LB0LE_1RA1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_01 : ~halts (TM_from_str "1RB0LG_1LC1LG_1LG0LD_1LE---_1RF1LB_1LD1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1RG0RD_1RE---_1LF1RB_1RD1LG_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF1RD_0RB0RE_1LB0RD_1RE1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF1LD_0LB0LE_1RB0LD_1LE1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_03 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RC0LD_1RA1LE_1RA0LF_0RF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LC0RD_1LA1RE_1LA0RF_0LF0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA1LB_1LE0RD_1RB0LF_---1LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA1RB_1RE0LD_1LB0RF_---1RG_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RB1LD_0LE0LC_1RA0LF_---0RD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LB1RD_0RE0RC_1LA0RF_---0LD_1LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0RC_0LE0LA_1LA---_1RB0LD_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0LC_0RE0RA_1RA---_1LB0RD_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_07 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LA_1RE0RC_0RF1LD_1LF1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RA_1LE0LC_0LF1RD_1RF1LA_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_08 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD1RA_0LF1LE_1RC1LD_1RG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD1LA_0RF1RE_1LC1RD_1LG---_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_09 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_0RG0LE_---0LF_1LC1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LB_0LG0RE_---0RF_1RC1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RG_0RG0LE_---0LF_1LC1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LG_0LG0RE_---0RF_1RC1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_11 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LB_1RG0LE_0RG1LF_1LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RB_1LG0RE_0LG1RF_1RA0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_12 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LB_1RG0LE_0RG1LF_1LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RB_1LG0RE_0LG1RF_1RA0RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_13 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RA_1RF1LE_1LA1LF_0RC0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LA_1LF1RE_1RA1RF_0LC0RD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_14 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1LC_1LF1LE_---0RC_0RB1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD1RC_1RF1RE_---0LC_0LB1RF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1RD_1LE0RD_1LA0LC_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LA_1RF1LD_1RE0LD_1RA0RC_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_16 : ~halts (TM_from_str "1RB0RA_0LC1LC_1RC1LD_1LE1RA_0LF1LG_0LC1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RC_1LC1RD_1RE1LA_0RF1RG_0RC1RB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_17 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LF0LD_0RE1LC_1LB1RG_1LA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RE_1RF0RD_0LE1RC_1RB1LG_1RA1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_18 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RA_0LE0LD_0RB0LF_1RA1LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1RD1LA_0RE0RD_0LB0RF_1LA1RG_0RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_19 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RA_1LB0LG_1LF1LG_1RA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LA_1RB0RG_1RF1RG_1LA1RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_20 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LA_1LE0RB_0RA0LF_0LG---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD0RA_1RE0LB_0LA0RF_0RG---_0RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_21 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0LG_1LE---_0RF1LC_0RC1RF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD0RG_1RE---_0LF1RC_0LC1LF_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_22 : ~halts (TM_from_str "1RB0RA_0RC1LF_0RD1LG_1LE0RC_1LA0LF_---1LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RF_0LD1RG_1RE0LC_1RA0RF_---1RC_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_23 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD1LF_1LE0LD_0RA0LF_1LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LA_0RD1RF_1RE0RD_0LA0RF_1RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5718_24 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LG_0LE---_0RA1LF_1LG0RC_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD0RG_0RE---_0LA1RF_1RG0LC_1RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
