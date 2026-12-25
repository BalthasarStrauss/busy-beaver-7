(* CTL7D_087.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 87) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_1LE1LC_0LF0RC_0RA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RG0RD_1RE1RC_0RF0LC_0LA1LB_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RD1LD_1RE1LB_1LB0LE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LD1RD_1LE1RB_1RB0RE_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LC1LC_0LE1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RC1RC_0RE1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE0LC_1LB0LF_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE0RC_1RB0RF_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE0LC_1LB1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE0RC_1RB1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE0LC_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE0RC_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE0LG_1LB0LF_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE0RG_1RB0RF_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE0LG_1LB1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE0RG_1RB1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE1RB_1LB1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE1LB_1RB1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE0LG_1LB0RG_1RD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE0RG_1RB0LG_1LD0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1LF_1LB---_0RG0LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1RF_1RB---_0LG0RF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1RD_1LB0LG_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1LD_1RB0RG_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1RD_1LB1LC_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1LD_1RB1RC_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF1LD_1RE1LA_1LB0LE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF1RD_1LE1RA_1RB0RE_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF1LD_1RE1LB_1LB0LE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF1RD_1LE1RB_1RB0RE_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF1RD_1RE1LD_1LB0LE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF1LD_1LE1RD_1RB0RE_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_16 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RG0LD_1LE0LD_1RB0LB_0RC---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LG0RD_1RE0RD_1LB0RB_0LC---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_17 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LF1LD_0RD0LE_1LF---_1LA0LB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RF1RD_0LD0RE_1RF---_1RA0RB_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_18 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LD_0LE0LF_1LB---_0RA1RE_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LD0RD_0RE0RF_1RB---_0LA1LE_0LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_19 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_0LB0RC_---0RF_0RA0LB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LE0RD_0RB0LC_---0LF_0LA0RB_1RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_20 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RF1LD_1LE0LB_1RF1LE_---1RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LF1RD_1RE0RB_1LF1RE_---1LA_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_21 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1LE_1RF0LC_0RD0LG_0RA1RE_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1RD1RE_1LF0RC_0LD0RG_0LA1LE_0LC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_22 : ~halts (TM_from_str "1RB0RB_1RC0LB_0LD0RG_1LE1LD_1LF1RB_0RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_0RD0LG_1RE1RD_1RF1LB_0LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_23 : ~halts (TM_from_str "1RB0RB_1RC0LB_1LD1RG_0RF0LE_0LD1LE_0LG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1RD1LG_0LF0RE_0RD1RE_0RG0LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_087_24 : ~halts (TM_from_str "1RB0RB_1RC0LD_0RD1RB_1LE1RF_1LC0LG_1LG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_0LD1LB_1RE1LF_1RC0RG_1RG1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
