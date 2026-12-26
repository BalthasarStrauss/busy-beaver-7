(* CTL7D_1330.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1330) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0LE_1RA0LC_0LC1LC_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0RE_1LA0RC_0RC1RC_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_01 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RA1LE_---0LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD1RC_1LA1RE_---0RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_03 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_0LC1LF_1RE1RF_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_0RC1RF_1LE1LF_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_04 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD1RE_1LB1LD_---0RF_1RA1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD1LE_1RB1RD_---0LF_1LA1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LB1RC_1LE0LF_---1LC_0RA1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RB1LC_1RE0RF_---1RC_0LA1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0LE_1LB0RE_1RF---_0RC0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1LD0RE_1RB0LE_1LF---_0LC0RA_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_07 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD---_1LB1RE_1RF1LG_0RG1RD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD---_1RB1LE_1LF1RG_0LG1LD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_08 : ~halts (TM_from_str "1RB0LG_0RC0LG_0LC1RD_1RE0RG_1LF0RF_---1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_0RC1LD_1LE0LG_1RF0LF_---1RB_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE1RF_1LA0LF_0RB---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1RG_1RE1LF_1RA0RF_0LB---_1RA1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0RG_0LE1LD_1LF1LC_0LG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0LG_0RE1RD_1RF1RC_0RG---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RF_1LE0LA_0LF1LC_0RD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LF_1RE0RA_0RF1RC_0LD1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RF_1LE0LA_1LD1LC_0RE1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LF_1RE0RA_1RD1RC_0LE1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_13 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD1RA_0RE---_1LF1LE_0LA0LE_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD1LA_0LE---_1RF1RE_0RA0RE_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_14 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RF_0LE0LC_1LF0LE_1RC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LF_0RE0RC_1RF0RE_1LC1RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_15 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1RB_1LE---_1LF1LG_0LA0LE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1LB_1RE---_1RF1RG_0RA0RE_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_16 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_0RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_17 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LE0RD_1RF1RC_0LG1LF_1RA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RE0LD_1LF1LC_0RG1RF_1LA0RC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_18 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA1LD_0LE0RA_0LF0LA_1LG---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LA1RD_0RE0LA_0RF0RA_1RG---_0RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_19 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0RB_1RC1LA_1RF0LC_---1LD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE0LB_1LC1RA_1LF0RC_---1RD_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_20 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LD_0RB1LA_0RF---_1LA1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1RD_0LB1RA_0LF---_1RA1RF_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LE0LA_1LF0LE_0RA1LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RE0RA_1RF0RE_0LA1RB_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_0RB1LF_1RA1RE_---0LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA1RD_0LB1RF_1LA1LE_---0RC_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1RE1LA_1RA0LE_1LC1RF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1LE1RA_1LA0RE_1RC1LF_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1330_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LC_1RA0RC_0RG---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_1RC0RC_1LA0LC_0LG---_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
