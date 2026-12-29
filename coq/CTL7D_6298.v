(* CTL7D_6298.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6298) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_00 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LB0LE_1LF0LD_1LA1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RB0RE_1RF0RD_1RA1RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_01 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LF0LE_1LG0LD_0RA---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RF0RE_1RG0RD_0LA---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_02 : ~halts (TM_from_str "1RB1LB_1RC0RC_0RD0LA_0RE0RD_1RF0LG_1LA---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LC_0LD0RA_0LE0LD_1LF0RG_1RA---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_1LE1LG_1RF1LB_---0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_1RE1RG_1LF1RB_---0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_04 : ~halts (TM_from_str "1RB1LD_1LC---_0LC1RA_0RB1RE_0RF0RE_0RD0LG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RC1LA_0LB1LE_0LF0LE_0LD0RG_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_05 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA1RB_1LE0RB_1RF0LC_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA1LB_1RE0LB_1LF0RC_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0LG0RE_1LE0LA_0RB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_0RG0LE_1RE0RA_0LB0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA0LD_0LA1LA_1LG1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA0RD_0RA1RA_1RG1LC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_08 : ~halts (TM_from_str "1RB1LE_1LC0LG_1LB1LD_0LE0LD_0RF0RC_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1RB1RD_0RE0RD_0LF0LC_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LF_0LD1RA_0RF0RB_0RG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1RF_0RD1LA_0LF0LB_0LG1RB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LA_0LD1RA_1LB0RF_---0RC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1RA_0RD1LA_1RB0LF_---0LC_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_11 : ~halts (TM_from_str "1RB1LF_0LC---_0RC1RD_1LE1RF_1LA1LF_1LG0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_0LC1LD_1RE1LF_1RA1RF_1RG0LD_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RF_0LE1RB_1LA---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_0LD0RG_1RE1LF_0RE1LB_1RA---_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RA_1LE---_0LE0LF_0LG0LA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LA_1RE---_0RE0RF_0RG0RA_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1RE1RC_1LA1LB_---1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1LE1LC_1RA1RB_---1RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_15 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_16 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD0LA_0RE1LC_0RF0RD_1LB---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD0RA_0LE1RC_0LF0LD_1RB---_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_17 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD---_1LE1LA_0LB0LE_1RD1RF_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD---_1RE1RA_0RB0RE_1LD1LF_1RB1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_18 : ~halts (TM_from_str "1RB1LG_0RC1LA_0RD0RB_1LE0RF_0LE1RD_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_0LD0LB_1RE0LF_0RE1LD_1LG---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_19 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0LF_0RE0LD_0LC0RB_1LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0RF_0LE0RD_0RC0LB_1RA0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_20 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RF0LD_0RD1LE_1LB0LC_0LG1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1LF0RD_0LD1RE_1RB0RC_0RG1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_21 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LC_1RE0RA_1LE0RF_---0RG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1RC_1LE0LA_1RE0LF_---0LG_1RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_22 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0RB_0RA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD0LB_0LA0RE_1RF1RC_---0RG_0RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_23 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1RE_0RB0LD_1LA1LE_0LE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1LE_0LB0RD_1RA1RE_0RE0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6298_24 : ~halts (TM_from_str "1RB1RB_0LC1LE_0RC1RD_1LB1RE_1LF0RD_1RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1RE_0LC1LD_1RB1LE_1RF0LD_1LA0RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
