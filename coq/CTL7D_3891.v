(* CTL7D_3891.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3891) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_00 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LA0RD_1LC---_1RC0LF_1LA1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RA0LD_1RC---_1LC0RF_1RA1RG_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_01 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1RE0LC_0LE1RF_1LC0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1LE0RC_0RE1LF_1RC0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_02 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RA0RC_0RF0RG_1RD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LA0LC_0LF0LG_1LD1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RF_1RE1LF_1RF0LF_1RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LF_1LE1RF_1LF0RF_1LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_05 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD---_1LE1LF_0RA0LF_1LG0LA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD---_1RE1RF_0LA0RF_1RG0RA_0RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_06 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RA_1LB1LE_0RF0LB_---1LG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1LA_1RB1RE_0LF0RB_---1RG_1LG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_07 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD---_0LA0RG_1LF0LD_1LG1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1LD---_0RA0LG_1RF0RD_1RG1RF_1LA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_08 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD0RG_1LA0LC_0RC0RD_---1RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD0LG_1RA0RC_0LC0LD_---1LB_1RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_09 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LG_0RA0LF_1RC0RE_1LC---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RG_0LA0RF_1LC0LE_1RC---_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_10 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RE1LF_1LD0RF_1RA1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LE1RF_1RD0LF_1LA1RG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LG0RD_0LD1RE_1LF0RA_0LC1LC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG0LD_0RD1LE_1RF0LA_0RC1RC_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_12 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA1LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_13 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA1LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_14 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0RB0RA_0RF1LB_---1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_0LB0LA_0LF1RB_---1LG_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_15 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA1LA_1LB1LD_---1RF_1LB1RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0LA1RA_1RB1RD_---1LF_1RB1LG_0LG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_16 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LF_---1LG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RF_---1RG_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_17 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD0LB_1LE0RC_0LD0RF_---1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD0RB_1RE0LC_0RD0LF_---1LG_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA0LD_0LB0LG_1RA0LF_1LC1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA0RD_0RB0RG_1LA0RF_1RC1RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0RB0LB_1RB0RF_0RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0LB0RB_1LB0LF_0LG0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_20 : ~halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_1LC0LF_1RA1RG_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1LA0RD_1RC0RF_1LA1LG_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1RB1RF_0RC1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1LB1LF_0LC1LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_23 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LD_1RE1LE_1RA0LC_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RD_1LE1RE_1LA0RC_0RE1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3891_24 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_0RA1RE_1RD0LF_0RA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_0LA1LE_1LD0RF_0LA0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
