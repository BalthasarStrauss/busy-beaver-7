(* CTL7D_3583.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3583) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LE_1LE0LG_0LF0LD_1LA0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RE_1RE0RG_0RF0RD_1RA0LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LE_1LE0RB_0LG1LF_1LE---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0RE_1RE0LB_0RG1RF_1RE---_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1LA0RB_0LD1RF_1LG---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0RF_1RA0LB_0RD1LF_1RG---_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA0RF_1LF1LE_0LD1LA_0LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1RA0LF_1RF1RE_0RD1RA_0RA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_04 : ~halts (TM_from_str "1RB0RE_0RC1RD_1RD0RG_1LE1RA_1LA0LF_0LE0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1LD0LG_1RE1LA_1RA0RF_0RE0LC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_05 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD0LE_1LE0RB_1RF0LC_0RA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD0RE_1RE0LB_1LF0RC_0LA0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_06 : ~halts (TM_from_str "1RB0RE_1LB1RC_1RF1LD_---0LE_1RC0LC_1LG0LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_1LF1RD_---0RE_1LC0RC_1RG0RA_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_07 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA0LG_1RA0RF_0LC0LG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA0RG_1LA0LF_0RC0RG_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_08 : ~halts (TM_from_str "1RB0RE_1LC---_1LE1LD_1RC0RA_0LF1LE_1RD0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE1RD_1LC0LA_0RF1RE_1LD0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_09 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1RD_0RC1LA_0LF1LE_1RG0LD_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RF1LD_0LC1RA_0RF1RE_1LG0RD_0LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_10 : ~halts (TM_from_str "1RB0RE_1LC0LA_---0LD_1RA0LF_1RF1LE_1RG1LC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_---0RD_1LA0RF_1LF1RE_1LG1RC_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_11 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RF1LD_1RC1LE_0LD0LE_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LF1RD_1LC1RE_0RD0RE_0LA0LG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0LD_1LB1LB_1RG1RF_0RA---_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0RD_1RB1RB_1LG1LF_0LA---_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_13 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1RD0LB_1RF0RB_1RA1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_1LD0RB_1LF0LB_1LA1LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_14 : ~halts (TM_from_str "1RB0RE_1LC0LD_---1LD_1LE1LF_1RA1LE_1LF0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_---1RD_1RE1RF_1LA1RE_1RF0RG_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_15 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LC_1RE0LB_1LB0RF_1LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RC_1LE0RB_1RB0LF_1RG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_16 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1RA0LF_0LD1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1LA0RF_0RD1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_17 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_1RA0LF_1RG1RF_1RC0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA1RD_1LA0RF_1LG1LF_1LC0RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_18 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1LE1LG_1RA0LD_1LC---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1RE1RG_1LA0RD_1RC---_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_19 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LB_0RA1LE_0LB0LF_1RF1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RB_0LA1RE_0RB0RF_1LF1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_20 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE0LD_1LB0LF_1LD0RF_1LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LE0RD_1RB0RF_1RD0LF_1RG1RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_22 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LB1LE_1LD1RA_1LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_1RB1RE_1RD1LA_1RG1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_1LC0LC_1RF1RB_---1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB1RD_1RC0RC_1LF1LB_---1LG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3583_24 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LA1LD_0RE1LE_1LC0LE_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RA1RD_0LE1RE_1RC0RE_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
