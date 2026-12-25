(* CTL7D_1103.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1103) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LF_1RE0LA_1RA1RF_1LA1RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RF_1LE0RA_1LA1LF_1RA1LG_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD1LB_1RE1LD_0RF1RE_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_0RD1RB_1LE1RD_0LF1LE_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_02 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1RB_1RE0LE_0RF1LG_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1LB_1LE0RE_0LF1RG_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_03 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RB_0LA1RE_0RG1RF_0RD1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LB_0RA1LE_0LG1LF_0LD1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_04 : ~halts (TM_from_str "1RB1LC_0LA1RC_1LD0LF_1RE0RF_1LA0RD_1RE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_1RD0RF_1LE0LF_1RA0LD_1LE0RG_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_1RB1RE_---1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_1LB1LE_---1LG_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1LF_---1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1RF_---1LG_1RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RG_---1RB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LG_---1LB_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB1LB_1RF1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB1RB_1LF1RC_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_1RG1RE_0RB1RE_1RC1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_1LG1LE_0LB1LE_1LC1RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_10 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LA_1RE0LC_1RF0LF_1RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RA_1LE0RC_1LF0RF_1LB1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_11 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LC_0LA1RF_0RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RC_0RA1LF_0LG0LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LD0LD_1LA0RB_1RD0LF_1LG---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_1RD0RD_1RA0LB_1LD0RF_1RG---_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1103_13 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LD_0LE0LC_1RF1LA_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LD1RD_0RE0RC_1LF1RA_1LG1LB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1103_14 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1RD_0RB0LD_1LA0RC_0LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LE1LD_0LB0RD_1RA0LC_0RG---_0LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1103_15 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE1RD_0RB0LF_1LA0RC_0RB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LE1LD_0LB0RF_1RA0LC_0LB0RD_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_16 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LG_0LE0LD_1RE1LF_0LA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0RG_0RE0RD_1LE1RF_0RA1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1103_17 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RG_0LE1LC_0RA1LE_0LE1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LG_0RE1RC_0LA1RE_0RE1RA_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_18 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LG_0LE0LD_1LA1LE_0RB1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RG_0RE0RD_1RA1RE_0LB1LB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_19 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0RB_0RE1LF_1LA1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1LD0LB_0LE1RF_1RA1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_20 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LF_0RE1RB_1RF0RC_0RG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RF_0LE1LB_1LF0LC_0LG1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_21 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD---_1LA1LE_0LG0RF_1RD1RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD---_1RA1RE_0RG0LF_1LD1LE_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_22 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RF0RE_0RA0LC_0LA1RD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LF0LE_0LA0RC_0RA1LD_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_23 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_1RB1RE_1LE0RF_0LA1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_1LB1LE_1RE0LF_0RA1LD_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1103_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RG_1RF1LE_---0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1LG_1LF1RE_---0LG_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
