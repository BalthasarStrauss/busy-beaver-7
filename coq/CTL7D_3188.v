(* CTL7D_3188.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3188) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_00 : ~halts (TM_from_str "1RB0LF_1RC---_1LD---_1LF0RE_1RC1RD_0LG1LD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD---_1RF0LE_1LC1LD_0RG1RD_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_01 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1LF_1RE1RG_1LF0RA_1RC0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1RF_1LE1LG_1RF0LA_1LC0RA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_02 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD1LB_1RA1LE_0LD1LF_1LC0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1RD1RB_1LA1RE_0RD1RF_1RC0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LG1LE_1LD1LA_1LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RG1RE_1RD1RA_1RA0RE_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LG1RE_0LC1LF_1LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_0RG1LE_0RC1RF_1RA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1RE0RF_1LF0RG_1LA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1LE0LF_1RF0LG_1RA0RA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RE_0LC0RG_1LF0LF_1RB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LE_0RC0LG_1RF0RF_1LB0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RA_1LE0LD_1LA1RC_0LE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LA_1RE0RD_1RA1LC_0RE1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE1RG_1LD1RF_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LA_0LE1LG_1RD1LF_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_09 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LB_1RG1RE_---1LF_1LA0LA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RB_1LG1LE_---1RF_1RA0RA_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RG_1LA1LD_0RA0LE_0LD1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LG_1RA1RD_0LA0RE_0RD1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RD_1LE1RC_1LA0RA_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LD_1RE1LC_1RA0LA_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RE_0LE0RF_1RF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LE_0RE0LF_1LF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_1LF1LE_0LD0RF_1LA0LB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_1RF1RE_0RD0LF_1RA0RB_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_14 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1LE_---0RE_1RF1LA_1RA1RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1RE_---0LE_1LF1RA_1LA1LG_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1LF0LE_0RA1RF_1LA0LA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_1RF0RE_0LA1LF_1RA0RA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_16 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LD0RE_1RA1LA_1RF---_1RD1RC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1RD0LE_1LA1RA_1LF---_1LD1LC_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_17 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_1RC1LA_1LF0LE_1RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_1LC1RA_1RF0RE_1LG0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_18 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LA---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RA---_1RD0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_19 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RB1RD_1LE---_1RF1RE_1LA0RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LB1LD_1RE---_1LF1LE_1RA0LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_1LE1RA_---0RF_1RC0RA_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_1RE1LA_---0LF_1LC0LA_1LG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_21 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RF1LD_0LE1RB_0RB0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LF1RD_0RE1LB_0LB0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_22 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RF1RD_1LE0RE_1RC1LA_1RA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LF1LD_1RE0LE_1LC1RA_1LA---_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_23 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE0LA_0LF0LD_1RB1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE0RA_0RF0RD_1LB1RD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3188_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LE1RB_---0LF_1LC1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RA_1RE1LB_---0RF_1RC1RD_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
