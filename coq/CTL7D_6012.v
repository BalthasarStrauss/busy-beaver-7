(* CTL7D_6012.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6012) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LG_0LD0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RG_0RD0LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LB1LD_1RE1LC_1LD0LF_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RB1RD_1LE1RC_1RD0RF_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_02 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD1LD_1LC1LA_1RD1RE_0LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD1RD_1RC1RA_1LD1LE_0RG0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6012_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RB_1LB0LD_1LG1RF_1RC1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LB_1RB0RD_1RG1LF_1LC1LE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE1LG_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE1RG_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_05 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD1RC_1LA1RG_0LA0LE_0LB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD1LC_1RA1LG_0RA0RE_0RB0LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_06 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD1LF_1RE1LE_1LA1LG_0RA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD1RF_1LE1RE_1RA1RG_0LA1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RG1LD_1LE1LA_1RB0LC_1RE0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LG1RD_1RE1RA_1LB0RC_1LE0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LF_0RD1RB_0LC1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RF_0LD1LB_0RC1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE1LE_0RF0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE1RE_0LF0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0RB0RE_1RB1LC_1LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0LB0LE_1LB1RC_1RE0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1RF_1RB1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1LF_1LB1RG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE0LD_0RD1LA_1RA0RC_1RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE0RD_0LD1RA_1LA0LC_1LB1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA1RA_0LC0RE_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA1LA_0RC0LE_0RC1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LE_0RB0LG_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RE_0LB0RG_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_15 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RE1RD_1RE0RB_1LB0RD_1LG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_0LE1LD_1LE0LB_1RB0LD_1RG---_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_16 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LE0RD_0RC1LA_1LF---_0RG0LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RE0LD_0LC1RA_1RF---_0LG0RA_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_17 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1RF_0RG0RB_1LE0LA_0LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1LF_0LG0LB_1RE0RA_0RD1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LE1LD_0RB0LA_0LD1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RE1RD_0LB0RA_0RD1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_19 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LD_1RE1LD_0LG1RA_0RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RD_1LE1RD_0RG1LA_0LA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_20 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RA_1LE0LD_1RB0LD_0RG---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LA_1RE0RD_1LB0RD_0LG---_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_21 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_0LB0RG_---0LA_0LD1LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1LG_0RB0LG_---0RA_0RD1RC_1LA1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RA1LE_0LG1LC_0RA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LA1RE_0RG1RC_0LA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_23 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RD1LC_---1RB_0RF1RA_1LF0RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1LD1RC_---1LB_0LF1LA_1RF0LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6012_24 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LE_1RE1RF_1LC0LA_1RC0RB_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RE_1LE1LF_1RC0RA_1LC0LB_0LG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
