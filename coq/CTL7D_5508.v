(* CTL7D_5508.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5508) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RG_1LE1RA_0LF0LE_0RG0LC_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LG_1RE1LA_0RF0RE_0LG0RC_0LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_01 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RG_1LA0LD_0RF1RF_0LC1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LG_1RA0RD_0LF1LF_0RC1LE_1RC---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_02 : ~halts (TM_from_str "1RB0RE_0RC0RE_0RD0RB_1RE---_1LF0RC_1LF1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_0LD0LB_1LE---_1RF0LC_1RF1RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_03 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD0LG_0LD1RA_1LE0RF_---1RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD0RG_0RD1LA_1RE0LF_---1LC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_04 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LB1LD_1RA0LF_1RC1RE_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RB1RD_1LA0RF_1LC1LE_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA0RD_1RE0RF_1LB1RF_0RC0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_06 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LD0LC_1LE0LG_0RF1RB_0LG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1RD0RC_1RE0RG_0LF1LB_0RG1LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_0LE1LF_1LA0RA_1LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_0RE1RF_1RA0LA_1RG0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA0LF_0LE1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RF_1LA0RF_0RE1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA1LD_0LC0LB_0RG0LF_1RD0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA1RD_0RC0RB_0LG0RF_1LD0LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_10 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_1RE1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG0RF_1LE1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_11 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG1LF_1LE1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG1RF_1RE1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RF_0LF1RA_1LD0LA_0RB0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LF_0RF1LA_1RD0RA_0LB0LG_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_13 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_1LE0LG_1RA1RC_1RE0LA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_1RE0RG_1LA1LC_1LE0RA_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_14 : ~halts (TM_from_str "1RB0RF_0LC1RC_---1RD_1LE1RF_1LG0RA_1LD1RE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_---1LD_1RE1LF_1RG0LA_1RD1LE_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_15 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LG0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RG0LB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_16 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RB_0LD1RA_1LF1RG_0LE1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LB_0RD1LA_1RF1LG_0RE1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RE0LD_0RB0LG_1RA0LF_0LC---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0LE0RD_0LB0RG_1LA0RF_0RC---_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_18 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA0LD_1LE0LG_1LA0RB_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA0RD_1RE0RG_1RA0LB_0LA0RB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0LE1LG_1LF0RA_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_0RE1RG_1RF0LA_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0LE1LG_1LF1RE_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_0RE1RG_1RF1LE_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RC0LD_0RA1LF_1RA---_0LG0LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LC0RD_0LA1RF_1LA---_0RG0RF_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_22 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0RB_1LE0LD_0LF0LG_0RA---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD0LB_1RE0RD_0RF0RG_0LA---_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_23 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LA_0LF0RB_1LC1RE_0LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1RA_0RF0LB_1RC1LE_0RA1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5508_24 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_1LD1LE_0LE1RA_0RG0RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_0RD---_1RD1RE_0RE1LA_0LG0LF_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
