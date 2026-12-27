(* CTL7D_3101.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_00 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_01 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_02 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD0RA_1LE0LB_1LF0LE_0LA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD0LA_1RE0RB_1RF0RE_0RA0RF_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LE_1LE1LC_1RF0LD_---1RA_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1RE_1RE1RC_1LF0RD_---1LA_0LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_04 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0LC_1LE0RC_0RF0LC_1RD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0RC_1RE0LC_0LF0RC_1LD1LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_05 : ~halts (TM_from_str "1RB1RG_1LC---_1RG0LD_1RE0LC_1LF0LE_1RD0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LG0RD_1LE0RC_1RF0RE_1LD0RC_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_06 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD1LB_---1RE_0RF0RD_1RA0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LD1RB_---1LE_0LF0LD_1LA0LA_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD1LD_1LE1LC_0LF0LD_1LA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD1RD_1RE1RC_0RF0RD_1RA---_0LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF1RD_1LE1LD_0RF0LE_0LB1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF1LD_1RE1RD_0LF0RE_0RB1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA1LF_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA1RF_0LA1RF_0RG---_0RE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RE0LE_1LB0LE_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LE0RE_1RB0RE_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1RA0LF_0RC0RC_1RD0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RF0RD_1LA0RF_0LC0LC_1LD0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LB1LG_1RB1LF_1RA---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RB1RG_1LB1RF_1LA---_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD1LB_1LF1LE_0LD0LE_0RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD1RB_1RF1RE_0RD0RE_0LA0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LA0LD_0LE0LC_0RF---_1RF0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RA0RD_0RE0RC_0LF---_1LF0LC_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_15 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_0RE---_1RF1RE_1RA1LF_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RA0RC_0LE---_1LF1LE_1LA1RF_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_16 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_0RE0RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_0LE0LA_0LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_17 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD0RA_0RE---_1LF1LE_1RA0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD0LA_0LE---_1RF1RE_1LA0RE_0RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_18 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RA_1RE1LF_0LF1RB_0LB1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LA_1LE1RF_0RF1LB_0RB1RB_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_19 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1RE1RA_1LB1LF_1LE0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1LE1LA_1RB1RF_1RE0RB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_20 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB0LC_1LB0LF_1RF1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB0RC_1RB0RF_1LF1RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_21 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RG_1RC0LE_0LC1LF_0RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD1LG_1LC0RE_0RC1RF_0LF0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_22 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0LG_0LE0RF_0RA1LD_---0LD_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1LD0RG_0RE0LF_0LA1RD_---0RD_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_23 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LF_1RE1RA_0LC0RG_1LC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0RF_1LE1LA_0RC0LG_1RC0RB_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3101_24 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_1RB0LE_1LD0LF_1RF1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LE_1LB0RE_1RD0RF_1LF1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
