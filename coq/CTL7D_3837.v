(* CTL7D_3837.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3837) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_00 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0LF_0RA1LD_1LC0RB_---1LG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD0RF_0LA1RD_1RC0LB_---1RG_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RB_1RB0LA_0LF1LF_1RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0LB_1LB0RA_0RF1RF_1LD0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_04 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RB_0LG0RA_0LF0LC_1LA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LB_0RG0LA_0RF0RC_1RA0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RE_1LE1LG_1LA0LD_---0RB_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LE_1RE1RG_1RA0RD_---0LB_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD---_0LB1RA_0LF1LF_1RG0LE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD---_0RB1LA_0RF1RF_1LG0RE_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LA---_1RC0LF_1LE0LE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RA---_1LC0RF_1RE0RE_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_0RE---_0RF1LF_0LG0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1RD_0LE---_0LF1RF_0RG0LB_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_10 : ~halts (TM_from_str "1RB1LF_0LC1LC_---0RD_0RE1RD_1LF1LG_1LA0LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_---0LD_0LE1LD_1RF1RG_1RA0RE_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_11 : ~halts (TM_from_str "1RB1LF_0LC1LC_1RE1LD_0RB0LG_1LF0RC_---1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_1LE1RD_0LB0RG_1RF0LC_---1RA_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_12 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_0RE1RF_1LD1LE_0LA0RG_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_0LE1LF_1RD1RE_0RA0LG_0RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_13 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_---1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_---1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_14 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_0LG1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_0RG1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_15 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LA_1LE0RA_1LA1LC_1LD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0RA_1RE0LA_1RA1RC_1RD1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_16 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RD_1RE1LA_1RG1RC_1RF0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LD_1LE1RA_1LG1LC_1LF0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_17 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RG_1LE---_0LA1LE_1RC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1LG_1RE---_0RA1RE_1LC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_18 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RF_1LE0LE_0LA0LD_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LF_1RE0RE_0RA0RD_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_19 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RE_1LE0LC_0RA0LD_1RC---_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LE_1RE0RC_0LA0RD_1LC---_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_20 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0RG_0RE0LF_---1RC_0LB1LF_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0LG_0LE0RF_---1LC_0RB1RF_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_21 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD0RF_1LE1LD_1LF---_1RG0LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD0LF_1RE1RD_1RF---_1LG0RA_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_22 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LA1LA_1RE1LD_0RB0RD_0LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1RA1RA_1LE1RD_0LB0LD_0RC0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_23 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LD1LB_1RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RD1RB_1LD0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3837_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA1LB_0LC0RA_0LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA1RB_0RC0LA_0RC1RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
