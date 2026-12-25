(* CTL7D_102.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 102) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1LE0RF_1RA1RE_1RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1RE0LF_1LA1LE_1LG---_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1LE0RF_1RA1RE_1RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1RE0LF_1LA1LE_1LG---_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0LB0RF_0LA0RD_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0RB0LF_0RA0LD_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_1RE0LE_1RA0LF_0RD1LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---1RD_1LE0RE_1LA0RF_0LD1RG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_05 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RE0LD_0LB0RF_1LD1RA_0LG1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LE0RD_0RB0LF_1RD1LA_0RG1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_0LA0LA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_0RA0RA_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_0LA0LA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_0RA0RA_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_0LA0RC_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_0RA0LC_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_1LG0LA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_1RG0RA_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_1RC0LA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_1LC0RA_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_11 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_1RC0LA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_1LC0RA_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RD0LB_1LE1RC_1RF---_0RB0RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LD0RB_1RE1LC_1LF---_0LB0LA_0RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LD_0LE0LC_0RF1RB_1RE0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RD_0RE0RC_0LF1LB_1LE0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LD_0LE0LC_0RF1RB_1RE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RD_0RE0RC_0LF1LB_1LE0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LD_0LE0LC_0RF1RB_1RE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RD_0RE0RC_0LF1LB_1LE0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0RE_1RF0LC_0RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0LE_1LF0RC_0LD0LG_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RF1RD_1LE0LC_1LF0LD_1RG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LF1LD_1RE0RC_1RF0RD_1LG---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RG1RD_1LE0LC_1RF0LD_---1LD_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LG1LD_1RE0RC_1LF0RD_---1RD_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_19 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_0LE1LC_1RC1LG_0RB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LF0RD_0RE1RC_1LC1RG_0LB1LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_20 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_0LE1LC_1RC1RG_0RB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LF0RD_0RE1RC_1LC1LG_0LB1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_21 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LE0LD_1LC0RF_0RB0LC_1RG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RE0RD_1RC0LF_0LB0RC_1LG---_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1LA0LF_1RB1RG_1LG1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1RA0RF_1LB1LG_1RG1RD_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_23 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RE0LD_1LA1LF_1RA0LG_1RF0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LE0RD_1RA1RF_1LA0RG_1LF0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_102_24 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1LA1LF_1RA0LG_1RF0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1RA1RF_1LA0RG_1LF0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
