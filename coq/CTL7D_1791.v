(* CTL7D_1791.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1791) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_00 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RB_1LE---_0LF1LF_1LA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LB_1RE---_0RF1RF_1RA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_01 : ~halts (TM_from_str "1RB1RF_0RC1LA_1LD0RE_1LC---_1LF0RB_0LG0RE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1RD0LE_1RC---_1RF0LB_0RG0LE_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_02 : ~halts (TM_from_str "1RB1RF_0RC1LA_1LD1RA_1LE1LA_1LB0LD_0RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1RD1LA_1RE1RA_1RB0RD_0LG0LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_03 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD0LD_0RE1LG_1LA0LB_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD0RD_0LE1RG_1RA0RB_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_04 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_05 : ~halts (TM_from_str "1RB1RF_0RC1LB_0RD1LD_1LE0LF_1RA0LC_0LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_0LD1RD_1RE0RF_1LA0RC_0RG0LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_06 : ~halts (TM_from_str "1RB1RF_0RC1LC_0LD1RA_1RE0LG_1LB0LE_0RA1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_0RD1LA_1LE0RG_1RB0RE_0LA1LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_07 : ~halts (TM_from_str "1RB1RF_0RC1LC_1RD1RE_1LB0LD_0LA1RG_0RA---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1LD1LE_1RB0RD_0RA1LG_0LA---_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_08 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA0RE_1RC1LC_1LF0RB_0LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA0LE_1LC1RC_1RF0LB_0RG---_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_09 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1LC_1LE---_0RA1LG_0RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RB1RC_1RE---_0LA1RG_0LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_10 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1RC_1RE0LA_1LC0LE_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RB1LC_1LE0RA_1RC0RE_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_11 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD---_1LE0RA_1LA0LE_0RG1RD_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RD---_1RE0LA_1RA0RE_0LG1LD_0RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_12 : ~halts (TM_from_str "1RB1RF_0RC1LE_0LD0LB_1LE1LC_0RA1LD_0RA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_0RD0RB_1RE1RC_0LA1RD_0LA1LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_13 : ~halts (TM_from_str "1RB1RF_0RC1LE_0LD0RA_1LB1LA_1LD0LC_0RG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_0RD0LA_1RB1RA_1RD0RC_0LG0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_14 : ~halts (TM_from_str "1RB1RF_0RC1LE_0RD---_1LE0RE_1RA0LG_1LB0LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_0LD---_1RE0LE_1LA0RG_1RB0RG_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_15 : ~halts (TM_from_str "1RB1RF_0RC1LE_0RD---_1LE0RE_1RA0LG_1LG0LB_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_0LD---_1RE0LE_1LA0RG_1RG0RB_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_16 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_1RB---_1LB1LF_1RG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD1LA_1LB---_1RB1RF_1LG0RB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_17 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_1RD1LE_1LB1LF_1RG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD1LA_1LD1RE_1RB1RF_1LG0RB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_18 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD0LC_1LB0RA_0LB1LB_1RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD0RC_1RB0LA_0RB1RB_1LG1LD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_19 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD0RA_1LB0RA_0LB0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD0LA_1RB0LA_0RB0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_20 : ~halts (TM_from_str "1RB1RF_0RC1LF_0RD---_1LE0RE_1RA0LG_1LG0LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_0LD---_1RE0LE_1LA0RG_1RG0RG_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_21 : ~halts (TM_from_str "1RB1RF_0RC1LF_1RD0LE_1RE1RB_1LC1LB_1LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_1LD0RE_1LE1LB_1RC1RB_1RD0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_22 : ~halts (TM_from_str "1RB1RF_0RC1LF_1RD0LE_1RE1RB_1LC1LB_1LF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_1LD0RE_1LE1LB_1RC1RB_1RF0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_23 : ~halts (TM_from_str "1RB1RF_0RC1LG_0LD---_1LE0LG_1RA0LD_0RA0RD_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_0RD---_1RE0RG_1LA0RD_0LA0LD_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1791_24 : ~halts (TM_from_str "1RB1RF_0RC1LG_1LD1LE_0RC---_1RA0LA_1LG0RB_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1RD1RE_0LC---_1LA0RA_1RG0LB_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
