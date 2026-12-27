(* CTL7D_6106.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6106) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LD1RA_1LE0RF_0RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RD1LA_1RE0LF_0LG0LC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0RE1LG_0RF1RE_1LB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0LE1RG_0LF1LE_1RB0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD---_0RE0LA_0RF1RE_1LC1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD---_0LE0RA_0LF1LE_1RC1LG_0RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_0LD1RE_1RB0RG_1LF0RE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA---_0RD1LE_1LB0LG_1RF0LE_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RG_1LE0LA_0LF0RD_0RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LG_1RE0RA_0RF0LD_0LA0LF_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LD1RB_0RF0LE_0RB---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LE_0RD1LB_0LF0RE_0LB---_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD---_0RE0RD_1LF1LG_0LF1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_0LD---_0LE0LD_1RF1RG_0RF1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RE_0LA0LC_0RG0RF_0LG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LE_0RA0RC_0LG0LF_0RG0LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RF_0LA0LC_0RB0RE_0RG1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LF_0RA0RC_0LB0LE_0LG1LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_1RC0RF_---0RG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_1LC0LF_---0LG_0LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1LE_0RD1RE_1LB0RF_1LG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1RE_0LD1LE_1RB0LF_1RG0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_11 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RA_0RF0LE_0LB0LE_0RA---_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LA_0LF0RE_0RB0RE_0LA---_1LF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RB_1LE0RD_0LF---_1LG1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LB_1RE0LD_0RF---_1RG1RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_13 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD---_0RE0LA_0RF1RE_1LC0RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RD---_0LE0RA_0LF1LE_1RC0LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RG_---0LE_1LF1LD_0LG0LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LG_---0RE_1RF1RD_0RG0RF_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1RA_0RC1LE_1RC0LF_1RD1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD1LA_0LC1RE_1LC0RF_1LD1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_16 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RB1RD_1LA1RC_1LD1LG_1LC0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_1LB1LD_1RA1LC_1RD1RG_1RC0LC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_17 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RD1LA_1LE0RC_1LF1LC_---0LG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LD1RA_1RE0LC_1RF1RC_---0RG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RA_1LF0LB_0LG0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LA_1RF0RB_0RG0RE_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF0LB_0RG0LE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF0RB_0LG0RE_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF1LD_0RG0LE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF1RD_0LG0RE_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RA_0LA1LG_1LB1RF_1RC0RF_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LA_0RA1RG_1RB1LF_1LC0LF_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_22 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD1RA_1LA---_0RB0LF_0LG1LD_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD1LA_1RA---_0LB0RF_0RG1RD_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_23 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA1RA_1LA1LF_0LA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA1LA_1RA1RF_0RA0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6106_24 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RD_0LA1RA_1LF1LD_0RB0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LD_0RA1LA_1RF1RD_0LB0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
