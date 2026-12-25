(* CTL7D_355.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 355) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LB_1LA---_1LF1LE_1LA1RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RB_1RA---_1RF1RE_1RA1LF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_0LE1RE_---1LF_0LC1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RC_0RE1LE_---1RF_0RC1RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_1RE1LF_1LC0LF_---1LA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RC_1LE1RF_1RC0RF_---1RA_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_1LA1RF_0LA0LD_0RC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RD_1RA1LF_0RA0RD_0LC0LA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LE_0LE1RF_0LA1LC_0RB0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RE_0RE1LF_0RA1RC_0LB0LD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LF_1LA0RA_1RC0LC_0LA1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RF_1RA0LA_1LC0RC_0RA1RA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RF_1RE---_0LB1LB_0LF1RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LF_1LE---_0RB1RB_0RF1LG_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_07 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LD1RA_0LA1LB_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RD1LA_0RA1RB_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_08 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RD_1LB0RG_0LA1RF_0LB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LD_1RB0LG_0RA1LF_0RB---_0RA1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_09 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RF_1LA---_0LB1LB_0LF1RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LF_1RA---_0RB1RB_0RF1LG_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RF_1RE---_0LB1LB_0LF1RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LF_1LE---_0RB1RB_0RF1LG_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RG_0LF1LE_---1LD_1RA1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0RD0LG_0RF1RE_---1RD_1LA1RF_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RC_1LE1RD_0LB1LF_1LG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1LC_1RE1LD_0RB1RF_1RG1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RD_0RG0RA_0LF0LE_1RA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD0LD_0LG0LA_0RF0RE_1LA1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RD_1RG0RA_0LF0LE_1RA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD0LD_1LG0LA_0RF0RE_1LA1RE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RF_1RE1LA_1RC0LA_---0RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD0LF_1LE1RA_1LC0RA_---0LG_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_16 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RB_1LA0LD_1LD1RF_0RG---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD0LB_1RA0RD_1RD1LF_0LG---_0RD1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RB_1LA1RF_1LA0LE_1LC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD0LB_1RA1LF_1RA0RE_1RC1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_18 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0LB_0RA0LC_1RE1RF_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD0RB_0LA0RC_1LE1LF_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_19 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1RA_0LA1LD_1RF0LF_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1LA_0RA1RD_1LF0RF_1LG0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_20 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RG_0LE1RF_0LB1LE_1LA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LG_0RE1LF_0RB1RE_1RA0RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_21 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RG_0LE1RF_0LB1LE_1LA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LG_0RE1LF_0RB1RE_1RA1LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_22 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RG_1LE1RF_0LB1LE_1LA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LG_1RE1LF_0RB1RE_1RA0RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_23 : ~halts (TM_from_str "1RB0LE_1RC1LD_0LB0RE_0LG1LB_0LC1RF_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0RB0LE_0RG1RB_0RC1LF_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_355_24 : ~halts (TM_from_str "1RB0LE_1RC1LD_0LB0RE_0LG1LB_0LC1RF_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0RB0LE_0RG1RB_0RC1LF_1LA0RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
