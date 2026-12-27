(* CTL7D_3075.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3075) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG1LD_1RE---_1LB0RF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG1RD_1LE---_1RB0LF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB1RC_1RE---_1RF1RA_1LG0LB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RB1LC_1LE---_1LF1LA_1RG0RB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0RD_1LA1LE_0LD1LD_1RA0LB_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0LD_1RA1RE_0RD1RD_1LA0RB_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_03 : ~halts (TM_from_str "1RB0LG_1LC1LA_---1LD_1RE0LD_1RE0RF_1LG1RF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_---1RD_1LE0RD_1LE0LF_1RG1LF_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_04 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_1LB0RE_1LF1LA_1LG1LD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_1RB0LE_1RF1RA_1RG1RD_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_05 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RE0LD_1LC1LF_1LA0RE_---0LC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1LE0RD_1RC1RF_1RA0LE_---0RC_0RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_06 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LF1LD_0RE0LF_---1RF_1RB1LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RF1RD_0LE0RF_---1LF_1LB1RA_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_07 : ~halts (TM_from_str "1RB0LG_1RC---_0LC0RD_1RE1LD_1RF1LA_1LD0LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0RC0LD_1LE1RD_1LF1RA_1RD0RC_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD0RB_1RE---_0LE1RF_1LG0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD0LB_1LE---_0RE1LF_1RG0LB_1LD1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_09 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD0RB_1RE0LF_0LF1LG_1LB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD0LB_1LE0RF_0RF1RG_1RB1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_10 : ~halts (TM_from_str "1RB0LG_1RC0LC_0LD0RA_1RA1LE_1LC0LF_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_0RD0LA_1LA1RE_1RC0RF_1RG---_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RA_0LE0LD_1RF1LE_0RC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LA_0RE0RD_1LF1RE_0LC1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RC_1LE1RB_1LF1RD_0LG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LC_1RE1LB_1RF1LD_0RG---_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RA_---0LE_1LA1LE_1RE0LA_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LA_---0RE_1RA1RE_1LE0RA_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_14 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LC_1RA0LE_---0LF_0LG1LC_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RC_1LA0RE_---0RF_0RG1RC_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_15 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD1RA_1LE---_0LF0LE_1RF0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1LD1LA_1RE---_0RF0RE_1LF0LA_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_16 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_1RA0RE_---1LC_1RB0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_1LA0LE_---1RC_1LB0LB_0RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_17 : ~halts (TM_from_str "1RB0LG_1RC1LG_0LD0RD_1RF1RE_0RC---_1RG1RA_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_0RD0LD_1LF1LE_0LC---_1LG1LA_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0LF_0RE1LA_1LF0LA_1LG---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0RF_0LE1RA_1RF0RA_1RG---_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_19 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LA_1RE1LD_1RF0RA_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RA_1LE1RD_1LF0LA_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_20 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LC1RD_0RE---_1LF0RF_0LG0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RC1LD_0LE---_1RF0LF_0RG0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_21 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_1LA0RE_1LC1RA_0RE0RD_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD---_1RA0LE_1RC1LA_0LE0LD_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_22 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LA_1RE0LC_1RF0RD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RA_1LE0RC_1LF0LD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_23 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA0LF_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA0RF_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3075_24 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA1LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA1RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
