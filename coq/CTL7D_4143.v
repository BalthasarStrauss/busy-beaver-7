(* CTL7D_4143.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4143) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4143_00 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RB_1LE1LA_---0RA_0LA1LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD1LB_1RE1RA_---0LA_0RA1RC_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_01 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_0RE---_0LF1LF_1LA1LE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_0LE---_0RF1RF_1RA1RE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_02 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RG0RD_1LE1RB_1LA0LA_0LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0LG0LD_1RE1LB_1RA0RA_0RA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_03 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RD0LB_0RA1RE_0RF---_0RC1LG_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1LD0RB_0LA1LE_0LF---_0LC1RG_0RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4143_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RD1LB_1RE1RD_0LA---_0LG0LB_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LD1RB_1LE1LD_0RA---_0RG0RB_0RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4143_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_0LE1LF_1LA1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA0RD_0RE1RF_1RA1RC_1RG1LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4143_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---1RE_0RC0RA_1RD0LG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1RA_---1LE_0LC0LA_1LD0RG_0LC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_---1RB_1LG0LD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_---1LB_1RG0RD_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_1RE1RB_1RC1LB_0LC1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_1LE1LB_1LC1RB_0RC1RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LA_1RB0RD_1LG0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RA_1LB0LD_1RG0LG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_10 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_11 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_12 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RC1RD_0RA1RE_1RF1RC_1LA0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LC1LD_0LA1LE_1LF1LC_1RA0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_13 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LA1RD_0RC1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1RA1LD_0LC1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4143_14 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LG1LD_1RE0RG_---0RA_1RA1RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RG1RD_1LE0LG_---0LA_1LA1LB_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_15 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_16 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LA_0RE1LE_---0LC_1RG0LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA1RA_0LE1RE_---0RC_1LG0RG_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_17 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LA_0RE1LE_---0LC_1RG0LG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA1RA_0LE1RE_---0RC_1LG0RG_1LB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_18 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RA_0LE0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LA_0RE0RC_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RG_0LE0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LG_0RE0RC_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4143_20 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1RA1LD_1LF0RA_0RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1LA1RD_1RF0LA_0LG1RC_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_21 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---0LB_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---0RB_0LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_22 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0RG_0LC0LA_1LG1LA_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0LG_0RC0RA_1RG1RA_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_23 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC0LG_1LC0LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC0RG_1RC0RA_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4143_24 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LB_0LE0RG_1RB1LE_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RB_0RE0LG_1LB1RE_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
