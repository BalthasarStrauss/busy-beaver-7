(* CTL7D_1796.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1796) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_00 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1RE1LB_0RA1RG_1LD0RD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1LE1RB_0LA1LG_1RD0LD_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_01 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_0LE0LA_1RE1LF_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_0RE0RA_1LE1RF_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_0RE0LA_1RE1LB_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_0LE0RA_1LE1RB_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG0RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG0LC_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_04 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG0RC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG0LC_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG1RB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG1LB_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_06 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG1RB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG1LB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_07 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG1RD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG1LD_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE0RB_1RD0RA_1RB1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE0LB_1LD0LA_1LB1LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_09 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD0RB_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD0LB_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_10 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD0RB_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD0LB_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_11 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD0RB_0RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD0LB_0LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_12 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD1LD_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD1RD_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_13 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD1LD_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD1RD_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_14 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD1LD_0RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD1RD_0LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_15 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD1RC_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD1LC_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_16 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD1RC_0RG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD1LC_0LG---_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_17 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LE0LD_1LE---_0RA0LB_0RG0RD_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RE0RD_1RE---_0LA0RB_0LG0LD_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_18 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LF1LD_1LE---_0LC0LE_0RG1RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RF1RD_1RE---_0RC0RE_0LG1LD_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_19 : ~halts (TM_from_str "1RB1RF_1LC0LA_0RA0LD_1LE---_0LC0LB_0RG1LC_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0LA0RD_1RE---_0RC0RB_0LG1RC_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_20 : ~halts (TM_from_str "1RB1RF_1LC0LA_0RE0LD_0LC0LB_0RA1RG_1RE---_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0LE0RD_0RC0RB_0LA1LG_1LE---_0LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_21 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LD0LB_1RE0LC_0LF0RD_1RD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RD0RB_1LE0RC_0RF0LD_1LD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_22 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_1LC1LC_1RA0LC_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_1RC1RC_1LA0RC_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_23 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RA0LD_1RE0LE_1RB1LD_0LF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LA0RD_1LE0RE_1LB1RD_0RF0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1796_24 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RA0RD_1LE0LD_1LB0RC_1LE0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LA0LD_1RE0RD_1RB0LC_1RE0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
