(* CTL7D_3440.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3440) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_00 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE1RD_1RA1LB_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE1LD_1LA1RB_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_01 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LF1LD_0LE1RB_0RE0LB_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RF1RD_0RE1LB_0LE0RB_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_02 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RA1RD_---0RE_1LF1RG_0LB0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LA1LD_---0LE_1RF1LG_0RB0RF_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LE0LG_0RB0RF_1RG---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RE0RG_0LB0LF_1LG---_0RB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_04 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_1LB0LB_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_1RB0RB_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_05 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_0RE0LF_---1LC_1RG0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_0LE0RF_---1RC_1LG0RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_06 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RB0LD_1RA0LE_1LG1LF_0RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LB0RD_1LA0RE_1RG1RF_0LA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD0LC_1LA0LG_---0RF_0RA0LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD0RC_1RA0RG_---0LF_0LA0RF_1RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_08 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_09 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD0LD_1LE0RA_1LC0LF_0LE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1LD0RD_1RE0LA_1RC0RF_0RE1RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD1RA_1LG0LE_1LA1LF_1LB1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD1LA_1RG0RE_1RA1RF_1RB1RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_11 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RA_1LE0LD_1RA0LF_0RC---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD1LA_1RE0RD_1LA0RF_0LC---_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_12 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD0LD_1LE---_1LA1LF_0RA0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1LD0RD_1RE---_1RA1RF_0LA0RC_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_13 : ~halts (TM_from_str "1RB0RD_0LB0RC_1LD0LA_1RE1LD_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB0LC_1RD0RA_1LE1RD_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_14 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1RB0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1LB0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_15 : ~halts (TM_from_str "1RB0RD_0LC0LG_0LA1LD_1LE0RB_1RF0RF_1LB0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_0RA1RD_1RE0LB_1LF0LF_1RB0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_16 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RD_0LA1LF_1LE1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LD_0RA1RF_1RE1RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_17 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RB_1LE0LE_0RF0LD_0LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD1LB_1RE0RE_0LF0RD_0RA1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_18 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1LD_1LE0LG_1RF0LE_0LC0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD1RD_1RE0RG_1LF0RE_0RC0LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_19 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1RE_1RE---_1LG1LF_1LG0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD1LE_1LE---_1RG1RF_1RG0RE_1LB0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_20 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LD_1RE1RA_1LF0LC_1RC1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1LD0RD_1LE1LA_1RF0RC_1LC1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_21 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0LD_0RE0LC_1LB1RF_1RD1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD0RD_0LE0RC_1RB1LF_1LD1LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_22 : ~halts (TM_from_str "1RB0RD_1LC---_1RF1LD_0RE0LG_1LC0LB_1RA0RC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LF1RD_0LE0RG_1RC0RB_1LA0LC_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_23 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE0LD_1LB1LF_1RF0RF_1LA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE0RD_1RB1RF_1LF0LF_1RA0LC_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3440_24 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LG0LD_1LE1RD_1RF0LB_1RA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0RG0RD_1RE1LD_1LF0RB_1LA1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
