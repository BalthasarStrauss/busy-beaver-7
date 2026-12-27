(* CTL7D_6068.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6068) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_00 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RF_1LE1LA_1RD---_0RB0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LF_1RE1RA_1LD---_0LB0LG_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1LC_1LE1RA_0RD0LE_1LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD1RC_1RE1LA_0LD0RE_1RC1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RB_1LB1RC_0LF---_1LF1LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LB_1RB1LC_0RF---_1RF1RG_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_03 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RC_0RE---_1RA1LF_1LE0LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LC_0LE---_1LA1RF_1RE0RC_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF0LC_1LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF0RC_1RG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_05 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0RD_0RE0RC_1RF0RB_1LA---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD0LD_0LE0LC_1LF0LB_1RA---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_---1LB_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LB1RD_1RF0RE_0RB0RB_1LA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RB1LD_1LF0LE_0LB0LB_1RA---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1LE0RD_0RB1LA_1RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0RD_1RE0LD_0LB1RA_1LD---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0RD_1LF0LC_0RD1RE_1LD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0LD_1RF0RC_0LD1LE_1RD0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RB0LD_0RC1LE_0LF0LA_1RA---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LB0RD_0LC1RE_0RF0RA_1LA---_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_11 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_1RA0LE_1RC0LF_0RF1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_1LA0RE_1LC0RF_0LF1LB_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0RB1LF_1LG1RB_1LA0LA_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_0LB1RF_1RG1LB_1RA0RA_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE0LD_1LC0LA_1LF---_1LA0RF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE0RD_1RC0RA_1RF---_1RA0LF_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RE_0LB0RC_1LF1LG_---0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LE_0RB0LC_1RF1RG_---0RC_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_15 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LG_1LD0LE_1LA1RF_1RE---_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RG_1RD0RE_1RA1LF_1LE---_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_16 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1LE0LD_0RC0LF_1LA---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1RE0RD_0LC0RF_1RA---_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_17 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD---_1RE1RF_0RF1RA_1LG0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD---_1LE1LF_0LF1LA_1RG0LD_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_0RA0LE_---0LF_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_0LA0RE_---0RF_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_1LE1LD_1LB1LG_---1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LF_1RE1RD_1RB1RG_---1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_20 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RD_1LE1RA_---1LF_1LB1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LD_1RE1LA_---1RF_1RB1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_21 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RF_0LB1LE_0RC1LD_1RF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LF_0RB1RE_0LC1RD_1LF0LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_22 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1LE1RG_1LA0LF_0RC0LE_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_1LD---_1RE1LG_1RA0RF_0LC0RE_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_23 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RG1RD_1RE0LB_1LB0RE_---0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1LG1LD_1LE0RB_1RB0LE_---0RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6068_24 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_1LE0LB_1RF1RB_0LG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_1RE0RB_1LF1LB_0RG1LA_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
