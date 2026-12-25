(* CTL7D_583.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 583) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_00 : ~halts (TM_from_str "1RB0RD_0LC1RD_0LD1LC_1RE0LF_1RA---_0LB0LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LD_0RD1RC_1LE0RF_1LA---_0RB0RG_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_01 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LD_1RE0LC_0RA1LD_1RG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0RD1RD_1LE0RC_0LA1RD_1LG---_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_02 : ~halts (TM_from_str "1RB0RD_0LC1RF_0RB1RD_1LE0LD_1LC1LA_1RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0LB1LD_1RE0RD_1RC1RA_1LB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_03 : ~halts (TM_from_str "1RB0RD_0RC---_0LD1LF_1LE1RD_0LA1LC_1LG0LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0RD1RF_1RE1LD_0RA1RC_1RG0RE_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_04 : ~halts (TM_from_str "1RB0RD_0RC---_0RD0RC_0LE1LD_1RF0LF_1RG1LA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0LD0LC_0RE1RD_1LF0RF_1LG1RA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_05 : ~halts (TM_from_str "1RB0RD_0RC---_0RD1RC_0LE1LG_0RF0LD_1RG0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0LD1LC_0RE1RG_0LF0RD_1LG0LA_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_06 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LA_1RE0LC_1RA1LF_1LC0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RA_1LE0RC_1LA1RF_1RC0RG_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_07 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LE_0LE1LE_0LF0RF_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RE_0RE1RE_0RF0LF_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_08 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LG_0LE1RD_0RE1RF_0LC1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RG_0RE1LD_0LE1LF_0RC1LA_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_09 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0RF_1LE0LC_1RF0LD_1RA0RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0LF_1RE0RC_1LF0RD_1LA0LG_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_10 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LE_0RE0LC_1LF0LE_1RG1LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RE_0LE0RC_1RF0RE_1LG1RD_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_11 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RC_1LF0LE_1LB1LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LC_1RF0RE_1RB1RG_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_12 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1LE_0LE0RF_1RG1LF_0LD1LC_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD1RE_0RE0LF_1LG1RF_0RD1RC_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_13 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD---_0LE0LB_1RF0LF_0RG1LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD---_0RE0RB_1LF0RF_0LG1RG_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_14 : ~halts (TM_from_str "1RB0RD_0RC0LB_1RD0LE_0LD1LC_1RF1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RB_1LD0RE_0RD1RC_1LF1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_15 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LA1LD_1RA0LE_1LD0LF_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RC_1RA1RD_1LA0RE_1RD0RF_1RB1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_16 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE0LF_0RF1LD_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE0RF_0LF1RD_1LA0RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_17 : ~halts (TM_from_str "1RB0RD_0RC0LD_1RD1LG_1LE1RB_1LG0LF_0LA---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RD_1LD1RG_1RE1LB_1RG0RF_0RA---_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_18 : ~halts (TM_from_str "1RB0RD_0RC0LE_0RD0LF_1RE0LG_1LB0RG_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_0LD0RF_1LE0RG_1RB0LG_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_19 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD0RA_0LE1RF_0RF0LE_0LG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD0LA_0RE1LF_0LF0RE_0RG1LC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_20 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD0LA_1LE1RD_0LA1LF_1LB0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1LD0RA_1RE1LD_0RA1RF_1RB0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_21 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD1RD_0LE1RA_1LA---_0LA1LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD1LD_0RE1LA_1RA---_0RA1RG_1RF1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_22 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD1RG_1RE1RF_1LB1LF_0LE1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD1LG_1LE1LF_1RB1RF_0RE1LA_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_23 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD0RE_1LE1LD_1RG0LF_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD0LE_1RE1RD_1LG0RF_1RC1RE_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_583_24 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RG_0LD0LE_1RF1LB_1RA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD1LG_0RD0RE_1LF1RB_1LA1RF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
