(* CTL7D_6767.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6767) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_00 : ~halts (TM_from_str "1RB0LB_1LC1RD_---1LD_1LA1LE_1RD1RF_1RG0RE_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_---1RD_1RA1RE_1LD1LF_1LG0LE_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6767_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_1LC0RB_1RG0RF_1RB1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_1RC0LB_1LG0LF_1LB1LD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD1LD_0LE0RA_1RA1LD_1RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LD1RD_0RE0LA_1LA1RD_1LE0LG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD1LD_0LE0RA_1RA1LD_1RE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LD1RD_0RE0LA_1LA1RD_1LE1LG_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC1LF_0RD0RG_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC1RF_0LD0LG_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0LD_0LE0LB_1RC0LD_0RB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF0RD_0RE0RB_1LC0RD_0LB0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_06 : ~halts (TM_from_str "1RB0LB_1RC---_0RD0LC_0RE0LG_1RF1RC_1LD0LA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD0RC_0LE0RG_1LF1LC_1RD0RA_0RF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LB1LF_0LA1LA_0RF1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LG_1RB1RF_0RA1RA_0LF1LC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_08 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD---_0RD1RE_1RF0RC_1LB0RD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RD---_0LD1LE_1LF0LC_1RB0LD_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_09 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD---_0RD1RE_1RF0RD_1LB0RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RD---_0LD1LE_1LF0LD_1RB0LC_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6767_10 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1LA_0LE1LA_1RB0LF_1LG---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1RA_0RE1RA_1LB0RF_1RG---_1RB0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_11 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD1LA_0RE0RA_1LF0LA_1LC---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD1RA_0LE0LA_1RF0RA_1RC---_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_12 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LC0LD_1RE1LA_0RF1LC_0RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RC0RD_1LE1RA_0LF1RC_0LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_13 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LC0LD_1RE1LA_0RG1LF_---0RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RC0RD_1LE1RA_0LG1RF_---0LA_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_14 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_---0LE_1RF1LA_0RG1LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_---0RE_1LF1RA_0LG1RD_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_15 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD1LB_0RE---_1LF0RG_0LF0LA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD1RB_0LE---_1RF0LG_0RF0RA_1LE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_16 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LA_1RE---_0RE0RF_1LG0LD_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RA_1LE---_0LE0LF_1RG0RD_0RG1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6767_17 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LF_1LA1LC_1LD0RE_0LG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RF_1RA1RC_1RD0LE_0RG---_1LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_18 : ~halts (TM_from_str "1RB0LC_0LC1LC_1RD1LB_0RD1LE_1RF0LG_0RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_1LD1RB_0LD1RE_1LF0RG_0LA0LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_19 : ~halts (TM_from_str "1RB0LC_0LC1RE_1RF1LD_1LA1RA_1LE0RB_1LF0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1LF1RD_1RA1LA_1RE0LB_1RF0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6767_20 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LD1LB_1RE1RG_0RF0LA_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_0RD1RB_1LE1LG_0LF0RA_0LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6767_21 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LD1LB_1RE0LA_0LA0RF_0RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RD1RB_1LE0RA_0RA0LF_0LA0LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6767_22 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LD1LB_1RE0LA_0RA0RE_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RD1RB_1LE0RA_0LA0LE_0LA1LG_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_23 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA1LF_0RD1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA1RF_0LD1RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6767_24 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0LG_0LE0LE_1LA0LF_1LA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD0RG_0RE0RE_1RA0RF_1RA1RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
