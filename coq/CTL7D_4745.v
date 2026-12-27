(* CTL7D_4745.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4745) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_00 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_0LE0LA_1LF0LA_0LB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_0RE0RA_1RF0RA_0RB0RG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0LG_0LC0LE_1LA1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0RG_0RC0RE_1RA1LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_02 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LB0LD_1RE1RA_1RD0RG_1LB0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RB0RD_1LE1LA_1LD0LG_1RB0LF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_03 : ~halts (TM_from_str "1RB0RC_1LC1LF_1LD1RC_0RC1LE_1LA0LD_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1RD1LC_0LC1RE_1RA0RD_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RD_1RG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LD_1LG1RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_05 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0RE_1LA0LE_0RF1LD_1LE1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0LE_1RA0RE_0LF1RD_1RE1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_06 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_1LE0LF_1RA0LD_1LG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_1RE0RF_1LA0RD_1RG0RB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_07 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0RD_1LF0RC_0LD0LG_1RC0LF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE0LD_1RF0LC_0RD0RG_1LC0RF_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1LA0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0RG0RB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_1RG0RB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_12 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RB_0LD1LE_1LF1LA_0LA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD0LB_0RD1RE_1RF1RA_0RA1RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1RD1RA_1LB0RE_0RG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB0RD_1LD1LA_1RB0LE_0LG1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1RD1RA_1LB0RE_1RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB0RD_1LD1LA_1RB0LE_1LE1LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RC1RG_1RA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LC1LG_1LA1LB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_16 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE1LD_1LC1LF_1RA1RE_0LC0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0LE1RD_1RC1RF_1LA1LE_0RC0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_1RB1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_1LB1LD_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_20 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_1LB0LB_0LA0RA_0RG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LE_1RB0RB_0RA0LA_0LG1RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1RE1RA_1RD0RA_1LB0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RB0RD_1LE1LA_1LD0LA_1RB0LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_22 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0LD_1LE0LB_1RF1RC_1RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0RD_1RE0RB_1LF1LC_1LA0LE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_0RB0LC_1LF0LA_1RA---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_0LB0RC_1RF0RA_1LA---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4745_24 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
