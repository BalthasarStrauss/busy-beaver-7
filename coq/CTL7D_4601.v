(* CTL7D_4601.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4601) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0LE_1LC0LE_0RA0LG_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0RE_1RC0RE_0LA0RG_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_01 : ~halts (TM_from_str "1RB0LF_1LC---_0RC1LD_1LE1RD_0RD1LA_0LG1LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LC1RD_1RE1LD_0LD1RA_0RG1RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_---0RD_1RE1LA_0LF0RB_1LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---0LD_1LE1RA_0RF0LB_1RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RC_1LE0RG_1LF0LF_0RC1LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LC_1RE0LG_1RF0RF_0LC1RA_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RE0LB_0RF1RB_0LC1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LE0RB_0LF1LB_0RC1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_05 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RC_1LE0RG_1LF0LF_0RC1LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LC_1RE0LG_1RF0RF_0LC1RA_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0RA_1RE0RG_1LF1LC_---1LE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD0LA_1LE0LG_1RF1RC_---1RE_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RE0LD_0RF1RA_0RC0RD_1LA0RG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_08 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RD_1LF0LE_1RG0LD_1LB1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1LD_1RF0RE_1LG0RD_1RB1LB_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD1LC_1RA1RF_---1RA_1RD0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD1RC_1LA1LF_---1LA_1LD0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_10 : ~halts (TM_from_str "1RB0RC_1LC---_1LF0LD_0RE0LG_1RF1RE_1LD1LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RF0RD_0LE0RG_1LF1LE_1RD1RA_0LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_11 : ~halts (TM_from_str "1RB0RD_0LC1RA_---1LD_0RD1LE_0LF1LC_1LA1LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_---1RD_0LD1RE_0RF1RC_1RA1RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_12 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD0RG_1LE1RB_0RA1LF_1LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_0RD0LG_1RE1LB_0LA1RF_1RA0RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_13 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LC_0RF1LE_1RG0LE_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RC_0LF1RE_1LG0RE_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LA0LD_0RE1LC_1LD1RE_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RA0RD_0LE1RC_1RD1LE_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_15 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0RG0RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_16 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RD0LC_1RA1RD_0LF0RG_1LD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LD0RC_1LA1LD_0RF0LG_1RD1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LC_1RA0LF_0RD0LE_0LC1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RC_1LA0RF_0LD0RE_0RC1RE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_18 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LE_1RF1LE_1LD0RC_1RA0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RE_1LF1RE_1RD0LC_1LA0LG_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_19 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1LC_0LE0RA_1RC0LF_1LG1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1RC_0RE0LA_1LC0RF_1RG1RF_1LA1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_20 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD1LE_1LC1RD_1LA0LC_1RG1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD1RE_1RC1LD_1RA0RC_1LG1LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_21 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD1LE_1LC1RD_1LA0LC_1RG1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_0LD1RE_1RC1LD_1RA0RC_1LG1LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_22 : ~halts (TM_from_str "1RB0RF_0LC---_0LC1RD_1RE0LC_1RF0RG_1LD0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0RC1LD_1LE0RC_1LF0LG_1RD0LE_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_23 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RC_---0RE_0RG1LF_1LA0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LC_---0LE_0LG1RF_1RA0RE_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4601_24 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LE1LD_0RE0LC_0RG1RA_1LA0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RE1RD_0LE0RC_0LG1LA_1RA0RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
