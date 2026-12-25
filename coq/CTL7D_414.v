(* CTL7D_414.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 414) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1LE1RC_0LA0LE_1LE0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1RE1LC_0RA0RE_1RE0LG_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_01 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0LE_1RG0LC_0LF0RA_1RC1LE_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0RE_1LG0RC_0RF0LA_1LC1RE_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_02 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RD_0LE1LC_1RF0LD_0RE1RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LD_0RE1RC_1LF0RD_0LE1LG_0RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_03 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_0RA1LE_1LC1RF_0LD0RC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LG_0LA1RE_1RC1LF_0RD0LC_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0LA0LC_1LA1LD_0LC0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0RA0RC_1RA1RD_0RC0LG_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_05 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0LA0LC_1LA1RD_0LC0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0RA0RC_1RA1LD_0RC0LG_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0LA0LC_1LE0LF_0LC0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0RA0RC_1RE0RF_0RC0LG_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_07 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_0LE0LF_0LA0RF_1LG0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_0RE0RF_0RA0LF_1RG0LB_0RA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1RE0RA_1LE0LA_1RG1LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1LE0LA_1RE0RA_1LG1RF_0LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_09 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RA_0LG0LA_1LD0LE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LA_0RG0RA_1RD0RE_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_10 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD1RE_0LA1LD_---0RA_1RB1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0RD1LE_0RA1RD_---0LA_1LB1RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD---_1LE0RG_1LB1LA_1RF1RD_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD---_1RE0LG_1RB1RA_1LF1LD_0RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_12 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RE_1LE1RG_1LE0LA_1RC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0LE_1RE1LG_1RE0RA_1LC1RF_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RG_1RE1LD_1LF0RF_0LA1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0LG_1LE1RD_1RF0LF_0RA1RA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RG_1RE1LD_1LF1RB_0LA1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0LG_1LE1RD_1RF1LB_0RA1RA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_15 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RG_1RE1LD_1LF1RB_1RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0LG_1LE1RD_1RF1LB_1LG1RA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_16 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1LC_0RE0LB_1LE1RF_1LC1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1RC_0LE0RB_1RE1LF_1RC1RG_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_17 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RE_1LB1RG_1LF1RC_1RA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LE_1RB1LG_1RF1LC_1LA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_18 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE1LD_1LF1RB_0LA1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE1RD_1RF1LB_0RA1RA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_19 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_0RC0LE_0RC1LF_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_0LC0RE_0LC1RF_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_20 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_0RE1LD_---1LA_1RA1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_0LE1RD_---1RA_1LA1RG_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_21 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RA_0RE---_1LF1LG_1LB1LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LA_0LE---_1RF1RG_1RB1RE_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_22 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RA_1LE0RE_---1RA_1RB1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LA_1RE0LE_---1LA_1LB1RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_23 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RG_1RE---_1LF0RF_0RG0LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LG_1LE---_1RF0LF_0LG0RB_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_414_24 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD---_1RE0LG_1RF1RC_1LD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD---_1LE0RG_1LF1LC_1RD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
