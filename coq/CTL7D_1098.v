(* CTL7D_1098.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1098) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1098_00 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1RC_0LE1RA_1LG1RF_1LE0RD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LD1LC_0RE1LA_1RG1LF_1RE0LD_0RA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RG1LD_1LE0LB_1RA1RC_0RB1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LG1RD_1RE0RB_1LA1LC_0LB1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RG1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE---_1RA0RA_1LG1RD_1LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1098_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA1LD_1LE1LD_0LB0LG_0LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA1RD_1RE1RD_0RB0RG_0RC1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1LD_1LB0LD_---0LF_0RG0RB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0LE1RD_1RB0RD_---0RF_0LG0LB_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LB_1LA1LC_1LB1RA_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RB_1RA1RC_1RB1LA_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RF0RG_1LF1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LF0LG_1RF1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1RE1LD_0RF1LC_1RA0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_1LE1RD_0LF1RC_1LA0RF_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_08 : ~halts (TM_from_str "1RB0RF_1LC1LD_---0LD_0LE1LE_0LF0LB_0LG1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_---0RD_0RE1RE_0RF0RB_0RG1RF_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_09 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LA1RD_0RB1LE_---0LF_1RD0LD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RA1LD_0LB1RE_---0RF_1LD0RD_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LC_0LE0RE_0RA0LC_0RG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RC_0RE0LE_0LA0RC_0LG0RF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RA1LD_1RC0LE_0LB0LF_0RA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LA1RD_1LC0RE_0RB0RF_0LA0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_12 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LC1RE_1RA---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RC1LE_1LA---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_13 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0LE1LD_1RF0LG_1RA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0RE1RD_1LF0RG_1LA0LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_15 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_16 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RD_1RE1LB_1RA0RC_---1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LD_1LE1RB_1LA0LC_---1RG_1LF1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_17 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_0LE1LD_1RE1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LE_0RE1RD_1LE1LA_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_18 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RF_1LB0LB_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LF_1RB0RB_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_19 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RA_1LE0LD_0LF1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD1LA_1RE0RD_0RF1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_20 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1RG_1LE1LD_1RB1LF_1RD0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1LG_1RE1RD_1LB1RF_1LD0RD_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_21 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LE_1LE1RD_0RA1LC_---1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RE_1RE1LD_0LA1RC_---1LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_22 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB0RG_0RE1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB0LG_0LE1RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_23 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1098_24 : ~halts (TM_from_str "1RB0RF_1RC1RB_0RD0LD_1LE0LE_1RA1LD_1RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_0LD0RD_1RE0RE_1LA1RD_1LG1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
