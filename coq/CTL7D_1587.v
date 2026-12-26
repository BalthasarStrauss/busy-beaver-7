(* CTL7D_1587.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1587) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_00 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD0LD_1RA1LC_0RG1LF_0RA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD0RD_1LA1RC_0LG1RF_0LA1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_01 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RA0LF_0RD1RA_0LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LA0RF_0LD1LA_0RG0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_02 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RA0LF_0RD1RA_1LG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LA0RF_0LD1LA_1RG0RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_03 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RA1LG_0RF1RE_0RA0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LA1RG_0LF1LE_0LA0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_04 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RE1LF_1RA1RD_1LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LE1RF_1LA1LD_1RG0RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_05 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RE1LF_1RA1RD_1LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LE1RF_1LA1LD_1RG0RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_06 : ~halts (TM_from_str "1RB1RE_0LC1LD_0LD1LC_1RA0RB_0RF0RG_0RC---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_0RD1RC_1LA0LB_0LF0LG_0LC---_1LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_07 : ~halts (TM_from_str "1RB1RE_0LC1LD_0LD1LC_1RA0RB_0RF0RG_1RA---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_0RD1RC_1LA0LB_0LF0LG_1LA---_1LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_08 : ~halts (TM_from_str "1RB1RE_0LC1LD_0RD0LB_1RA1LB_1RF0RG_0LG---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_0LD0RB_1LA1RB_1LF0LG_0RG---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_09 : ~halts (TM_from_str "1RB1RE_0LC1LD_0RD0LB_1RA1LB_1RF0RG_1RA---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_0LD0RB_1LA1RB_1LF0LG_1LA---_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_10 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1RA1LB_1RF0RG_0LG---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1LA1RB_1LF0LG_0RG---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_11 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1RA1LB_1RF0RG_0RB---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1LA1RB_1LF0LG_0LB---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_12 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RC1LB_1LF1RA_1LG0RD_1LE0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LC1RB_1RF1LA_1RG0LD_1RE0RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_13 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RC1LB_1LF1RA_1LG0RD_1LE0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LC1RB_1RF1LA_1RG0LD_1RE0LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_14 : ~halts (TM_from_str "1RB1RE_0LC1LE_0RA1LD_0RE---_1LB1RF_1LG0RC_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_0LA1RD_0LE---_1RB1LF_1RG0LC_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_15 : ~halts (TM_from_str "1RB1RE_0LC1LE_0RF0RD_0LE0LF_1LB0RA_1RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_0LF0LD_0RE0RF_1RB0LA_1LC0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_16 : ~halts (TM_from_str "1RB1RE_0LC1LE_0RF0RD_0LE0LF_1LB0RA_1RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_0LF0LD_0RE0RF_1RB0LA_1LC1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_17 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LD1LC_0RE0LB_0RA1RF_1LG1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_1RD1RC_0LE0RB_0LA1LF_1RG1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_18 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RE1LD_1LC0LD_---1RF_1LB1RA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_1LE1RD_1RC0RD_---1LF_1RB1LA_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_19 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD0LD_1RA1LC_0RG1LF_0RA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1RD0RD_1LA1RC_0LG1RF_0LA1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_20 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RE1LD_1LC0LD_1RF0RA_1LC1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1LE1RD_1RC0RD_1LF0LA_1RC1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_21 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RF0LD_1LE1LF_0RB0LG_1LC0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1LF0RD_1RE1RF_0LB0RG_1RC0RA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_22 : ~halts (TM_from_str "1RB1RE_0LC1RB_0LD1LD_1LE0RF_1LA0LB_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LB_0RD1RD_1RE0LF_1RA0RB_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_23 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA0LD_1LC1RD_0RA0LF_---0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA0RD_1RC1LD_0LA0RF_---0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1587_24 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
