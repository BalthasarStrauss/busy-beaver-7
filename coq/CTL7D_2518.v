(* CTL7D_2518.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2518) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_00 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0LE_1LA1LE_0LD1LC_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD0RE_1RA1RE_0RD1RC_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_01 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD1LG_1LE0LD_1RA0LD_0RE1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD1RG_1RE0RD_1LA0RD_0LE1RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_1LC1LC_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1LA0RC_1RC1RC_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_03 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---1RB_1LG1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---1LB_1RG1LA_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_04 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LD1LB_0LE0LF_0RF---_1RF1RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0RD1RB_0RE0RF_0LF---_1LF1LA_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_05 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE1LD_1LF0LE_0RA0LE_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE1RD_1RF0RE_0LA0RE_1RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_1LE0LC_1RF1LD_1RD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_1RE0RC_1LF1RD_1LD1RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_07 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA0LA_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA0RA_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_08 : ~halts (TM_from_str "1RB1RG_0RC1RD_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_09 : ~halts (TM_from_str "1RB1RG_1LC0LA_0LD0RD_1RA0RE_0LF0LC_1LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0RD0LD_1LA0LE_0RF0RC_1RD0LB_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_10 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LF1LD_0RE---_1RF0RF_1LG0LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RF1RD_0LE---_1LF0LF_1RG0RD_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_11 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RD1LB_1LF1RE_0RA0LF_---0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LD1RB_1RF1LE_0LA0RF_---0LG_1LD0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_12 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_1RF1RE_0RA---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_1LF1LE_0LA---_0RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_13 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0LF_0LE0LD_1LF1LC_1RB1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0RF_0RE0RD_1RF1RC_1LB1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_14 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1RF_0LB1LE_1LB0LD_---1LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD1LF_0RB1RE_1RB0RD_---1RA_1RD0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_15 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_16 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_17 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0LF_0RB1LD_1RA1LC_---1LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0RF_0LB1RD_1LA1RC_---1RE_1LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_18 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RA_0LE0LD_0RF0LA_1RF0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1LA_0RE0RD_0LF0RA_1LF0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_19 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD1RF_0LE1LA_0LA0LB_---1LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD1LF_0RE1RA_0RA0RB_---1RD_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_20 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD1RF_0RE0RA_1LF0RB_1LB0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD1LF_0LE0LA_1RF0LB_1RB0RE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2518_21 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1LG_1RF0LE_1LC1RD_---0LC_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD1RG_1LF0RE_1RC1LD_---0RC_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
