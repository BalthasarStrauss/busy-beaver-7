(* CTL7D_4904.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4904) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_1LA1RF_1LG0RB_1LE0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1LB_1RA1LF_1RG0LB_1RE0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RF1LA_0LC1RB_1LB1LD_0RG1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LF1RA_0RC1LB_1RB1RD_0LG1LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG1LD_0RA0LC_1LA---_0RD1RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG1RD_0LA0RC_1RA---_0LD1LA_1RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RA0LG_1LA---_0RD1RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1RD_0LA0RG_1RA---_0LD1LA_1RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RA0LG_1LA0LE_1RC---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1RD_0LA0RG_1RA0RE_1LC---_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE0RD_1RD0RB_1LF1LE_0LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LE0LD_1LD0LB_1RF1RE_0RD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_06 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LE0RG_1LF0LF_1RC0LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LF_1RE0LG_1RF0RF_1LC0RE_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_07 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_0RB0LE_1LF1RF_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_0LB0RE_1RF1LF_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_08 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_1RF0LE_1LG1RF_1LB1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_1LF0RE_1RG1LF_1RB1LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_09 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_10 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RF_1LB0RA_0LA1LE_---0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LF_1RB0LA_0RA1RE_---0LG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_11 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0LB_1LE0RC_---1LA_0RA1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0RB_1RE0LC_---1RA_0LA1RG_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_0LE1RA_1RG1LA_---1LE_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LB_0RE1LA_1LG1RA_---1RE_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_1LE1RA_1LG1LA_---1LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LB_1RE1LA_1RG1RA_---1RE_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0LF_0LG1LA_1RF0LF_1RA1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0RF_0RG1RA_1LF0RF_1LA1RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_15 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1LG1RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1RG1LG_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1RG0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1LG0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0RE0LE_1LA0LF_1LE0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0LE0RE_1RA0RF_1RE0LC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0RE0LE_1LA0LF_1LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0LE0RE_1RA0RF_1RE1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA---_1LA1LF_0LG0RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA---_1RA1RF_0RG0LF_1RE0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1RE1RB_1LA0LF_1RF1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1LE1LB_1RA0RF_1LF1RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LA_1LE0RG_1LA0LF_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RA_1RE0LG_1RA0RF_1LA0RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_22 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1RF_1LA1LD_1RC1LA_1RG---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1LF_1RA1RD_1LC1RA_1LG---_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_23 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RA1LA_1RA0LA_0RG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0LA1RA_1LA0RA_0LG1LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4904_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RG0LA_1LA0LA_1RB---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_0LG0RA_1RA0RA_1LB---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
