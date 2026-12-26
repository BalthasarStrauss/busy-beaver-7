(* CTL7D_2283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1LA0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE1LG_1RF---_0RA0LB_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE1RG_1LF---_0LA0RB_0RG0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LB_0RA---_1RF1LF_0RA1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RB_0LA---_1LF1RF_0LA1LA_1RB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_03 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LD1LB_1RE---_1RF0LG_0RA0RE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0RD1RB_1LE---_1LF0RG_0LA0LE_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RF1LD_1LA0LG_---1RC_0LA1RB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LF1RD_1RA0RG_---1LC_0RA1LB_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_05 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RF0LD_1LA0LA_0LB0RC_0LB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LF0RD_1RA0RA_0RB0LC_0RB0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LB_1LA0RD_1LF0LA_1RA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1RB_1RA0LD_1RF0RA_1LA0RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF1LD_0LE1LG_1LC0LE_---0RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LF1RD_0RE1RG_1RC0RE_---0LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_09 : ~halts (TM_from_str "1RB0LE_1RC---_1RD---_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD---_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_10 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LG_1LE1RF_0LA0LD_0RC0RF_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RG_1RE1LF_0RA0RD_0LC0LF_1RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RG_1LE0RF_1LA0LD_1RF1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LG_1RE0LF_1RA0RD_1LF1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1LA_0LG1LC_1LF0RD_---0LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1RA_0RG1RC_1RF0LD_---0RD_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LC_1RE0RC_1LF0RG_0LC1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RC_1LE0LC_1RF0LG_0RC1RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA1RG_1LA0LF_1RF1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA1LG_1RA0RF_1LF1RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_15 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LA_1LE1RD_1LF1LC_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1RA_1RE1LD_1RF1RC_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_16 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1RF_1LA1RA_1RF0LE_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD1LF_1RA1LA_1LF0RE_1RG---_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_17 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LE_1LA1RD_1RF0LD_1RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RE_1RA1LD_1LF0RD_1LB0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LA1LA_1LA0LA_1RB1RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RA1RA_1RA0RA_1LB1LG_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RD1LA_1RA0LA_1RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0LD1RA_1LA0RA_1LG1LE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RD_1LA0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LD_1RA0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0LA1LA_1RF0LA_0LD0LE_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0RA1RA_1LF0RA_0RD0RE_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_22 : ~halts (TM_from_str "1RB0LE_1RC1LC_0RD1RG_1LE0RE_1LA0LF_1LD1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_0LD1LG_1RE0LE_1RA0RF_1RD1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_23 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1LE1RB_1LF0LB_0LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1LG_1RE1LB_1RF0RB_0RB1RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2283_24 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD1LA_0RF1LC_---0LC_0RG1RF_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1RD1RA_0LF1RC_---0RC_0LG1LF_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
