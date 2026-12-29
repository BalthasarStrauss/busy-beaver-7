(* CTL7D_6322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_00 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0LC_0RB1LE_1LG1RF_0RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0RC_0LB1RE_1RG1LF_0LB1LE_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LA1LD_1LA0LF_1RG1RF_1RA1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RA1RD_1RA0RF_1LG1LF_1LA1LC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_02 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RB0LE_1LA0LG_1RB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LB0RE_1RA0RG_1LB0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_03 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD1LA_1LF0RE_---0RD_0LF1RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD1RA_1RF0LE_---0LD_0RF1LA_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_04 : ~halts (TM_from_str "1RB1LB_1RC1LG_1RD0RC_1LE0LG_0LE0RF_0RA0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RG_1LD0LC_1RE0RG_0RE0LF_0LA0LD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_05 : ~halts (TM_from_str "1RB1LC_0LB1RC_0RD0RC_1LB1LE_1LF---_1LG1RB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_0LD0LC_1RB1RE_1RF---_1RG1LB_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RB0LG_1LE0RD_1LF0RB_0LE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0LB0RG_1RE0LD_1RF0LB_0RE0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_07 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD1RC_1RG1LB_1LF0LD_1LA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD1LC_1LG1RB_1RF0RD_1RA0LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1RA0LE_1LA1LF_0LC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_1LA0RE_1RA1RF_0RC1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RB_1LE0LF_0LA0LE_1LB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD1LB_1RE0RF_0RA0RE_1RB0RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_10 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD1LA_0LE0RB_0LG1LF_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD1RA_0RE0LB_0RG1RF_1LG---_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_11 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LF1LA_0RF0LE_---0LC_0RG1RF_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RF1RA_0LF0RE_---0RC_0LG1LF_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RE_1LG0LC_0LF0LD_0RA---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LE_1RG0RC_0RF0RD_0LA---_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1LE0LD_0RF0RG_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LA_1RE0RD_0LF0LG_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_14 : ~halts (TM_from_str "1RB1LE_1LB0RC_1LA1LD_0LE---_1LF0RG_1RA0LC_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1RA1RD_0RE---_1RF0LG_1LA0RC_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LA_1LE1LB_1LE0LF_---0LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0RA_1RE1RB_1RE0RF_---0RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_16 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0LA_1LA1RD_1RF---_0LG1LC_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD0RA_1RA1LD_1LF---_0RG1RC_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_17 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_18 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB0LD_1LA1LE_0LF---_1LC0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LB0RD_1RA1RE_0RF---_1RC0LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_19 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RE0LD_0RD0RB_---1LF_1LA0LC_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0LE0RD_0LD0LB_---1RF_1RA0RC_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_20 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LB1RD_1LE1RC_1LB1LA_1LE0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1RB1LD_1RE1LC_1RB1RA_1RE0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_21 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LA_---1RB_1RF0LG_1LA0RB_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RA_---1LB_1LF0RG_1RA0LB_0RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_22 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RC_1LF1LE_0LF1LA_0RA0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LC_1RF1RE_0RF1RA_0LA0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0RG_0LE---_1LE1LF_1LE0LA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0LG_0RE---_1RE1RF_1RE0RA_0LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6322_24 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_1LF0LG_1RF1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_1RF0RG_1LF1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
