(* CTL7D_6072.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6072) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RB1LD_1LE0LC_0LC1LG_1RA1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0LB1RD_1RE0RC_0RC1RG_1LA1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_01 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE0RC_1LD0RA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LF_1RE0LC_1RD0LA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RA_0RA0LE_1LF0LD_0LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LA_0LA0RE_1RF0RD_0RC1RD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_03 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RA_0RA0LE_1LF0LD_0LC1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LA_0LA0RE_1RF0RD_0RC1RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_04 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LA---_1RE0RE_0LF1RD_0RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RA---_1LE0LE_0RF1LD_0LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_05 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE1LG_1LB1RE_1RD0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RC0RA_0LE1RG_1RB1LE_1LD0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_06 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA---_0RE1RD_1LF1RD_0LB0LF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_0RA---_0LE1LD_1RF1LD_0RB0RF_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_07 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD0LF_1LE0LE_1RA0RE_0LC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_1RD0RF_1RE0RE_1LA0LE_0RC1RG_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_08 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RA1LD_1LC1RE_---0RF_1LB1RC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LA1RD_1RC1LE_---0LF_1RB1LC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_09 : ~halts (TM_from_str "1RB0RE_0RC0RC_0RD0LF_1LE0RE_1LF1RA_1LC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LC_0LD0RF_1RE0LE_1RF1LA_1RC0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_1LE0LG_1RB1LF_0LC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_1RE0RG_1LB1RF_0RC0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LE_1RB1LF_1LG---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RE_1LB1RF_1RG---_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_0LE0LC_1RA0RG_0LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0LA1RD_0RE0RC_1LA0LG_0RB1LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_13 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RE1LD_1LB0LD_0RD1RE_0LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0LE1RD_1RB0RD_0LD1LE_0RG0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_0RE1LF_1LA0RA_1LG0LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_0LE1RF_1RA0LA_1RG0RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_1RE0LB_0RF0RG_1RA1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_1LE0RB_0LF0LG_1LA1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_16 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RB0LC_1RA0RE_1LF1RE_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LB0RC_1LA0LE_1RF1LE_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RC0LD_0RE1LE_0LF0LE_0RA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LC0RD_0LE1RE_0RF0RE_0LA0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_18 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LD1RE_1RF1LE_---1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RD1LE_1LF1RE_---1LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_19 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE1RD_0RA0LG_1LD1RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1RE1LD_0LA0RG_1RD1LA_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_20 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LE1LD_0LC0LG_0LF---_1LG1RF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_0RE1RD_0RC0RG_0RF---_1RG1LF_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_21 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RG0LD_1LE---_0RA0LE_0RG0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LG0RD_1RE---_0LA0RE_0LG0RB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_22 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RG1LD_1LE0LA_1RA1LB_1RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LG1RD_1RE0RA_1LA1RB_1LD0LG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_23 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0RA_1RE1LB_0LF1LF_1RC1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0LA_1LE1RB_0RF1RF_1LC1RE_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6072_24 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
