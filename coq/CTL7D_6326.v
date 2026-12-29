(* CTL7D_6326.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6326) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_00 : ~halts (TM_from_str "1RB0RC_0LB1RC_1RD0LF_1LE0RD_0RA0LB_1LF1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1LD0RF_1RE0LD_0LA0RB_1RF1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_01 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0RC_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_02 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RE1LD_1LA0LG_1RF0RD_0LF1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LE1RD_1RA0RG_1LF0LD_0RF1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_03 : ~halts (TM_from_str "1RB0RD_0RC0LC_0LD0RG_1LE0RG_1LC1LF_1RA---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RC_0RD0LG_1RE0LG_1RC1RF_1LA---_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_04 : ~halts (TM_from_str "1RB0RD_0RC0RF_0RD0LF_1LE---_0LE1RA_1LF0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_0LD0RF_1RE---_0RE1LA_1RF0LG_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LE0RD_0RG0RD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RE0LD_0LG0LD_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_06 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE0RD_1LC---_1RF0LG_0RC1RA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE0LD_1RC---_1LF0RG_0LC1LA_1RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RD_0RB0LE_1LA1LF_0LG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RD1LD_0LB0RE_1RA1RF_0RG---_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG1RD_0LE1RD_0LC1RF_0RB---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RG1LD_0RE1LD_0RC1LF_0LB---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LB1RD_0LD1RE_0RF0RE_1LD1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RB1LD_0RD1LE_0LF0LE_1RD1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE0RF_1LA0RA_0LG1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE0LF_1RA0LA_0RG1RF_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_11 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1LA_0LD0RA_0RF0LB_0RC0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1RA_0RD0LA_0LF0RB_0LC0RG_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6326_12 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RG_1LE0LD_0RF1LD_---0RB_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1LD1LG_1RE0RD_0LF1RD_---0LB_0LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_0RA0LD_---1RA_1RG0LE_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RC_0LA0RD_---1LA_1LG0RE_1LC1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_14 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LF0RA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RF0LA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_15 : ~halts (TM_from_str "1RB0RF_0RC1RD_0RD0RB_1LE---_0LE1RA_1LG1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_0LD0LB_1RE---_0RE1LA_1RG1RG_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_16 : ~halts (TM_from_str "1RB0RF_1LC1LF_---0LD_1RE1LG_0LE1RA_1LD0RE_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_---0RD_1LE1RG_0RE1LA_1RD0LE_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LC0LD_1LE0LC_1RA0RG_1RE---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RC0RD_1RE0RC_1LA0LG_1LE---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_18 : ~halts (TM_from_str "1RB0RG_0RC1LA_0LD---_1RE0LE_1LE0LF_0LF1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0RD---_1LE0RE_1RE0RF_0RF1LA_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_19 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE1LG_1LA1LF_0LC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE1RG_1RA1RF_0RC0LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_20 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1LD0LE_0RF0LD_0LG1RA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD---_1RD0RE_0LF0RD_0RG1LA_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_21 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LC_0LB0RE_1RF---_0RG1RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LD0RC_0RB0LE_1LF---_0LG1LE_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_22 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1LG_0LD1RA_1RC0RF_0RB0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1RG_0RD1LA_1LC0LF_0LB0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_1RF0LE_0RF1LE_0LG1RD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_1LF0RE_0LF1RE_0RG1LD_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6326_24 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF1RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF1LG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
