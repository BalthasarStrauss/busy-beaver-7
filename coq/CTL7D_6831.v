(* CTL7D_6831.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6831) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LC_1LE0LA_1RB0RF_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RC_1RE0RA_1LB0LF_1LG0LA_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0LC1LF_1RF0RF_0RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_0RC1RF_1LF0LF_0LA0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_02 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LD0LD_0RE0LG_1LA1RF_1RE1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1RD0RD_0LE0RG_1RA1LF_1LE1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6831_03 : ~halts (TM_from_str "1RB0LB_1LC1RA_0RD0LC_0LB1RE_1LD0RF_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0LD0RC_0RB1LE_1RD0LF_0LE0LG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_04 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LE0RD_1LF1LC_1LF0LD_0RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RE0LD_1RF1RC_1RF0RD_0LG0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC0LB_0RB0RF_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC0RB_0LB0LF_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC0LB_0RB0RF_0RA1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC0RB_0LB0LF_0LA1LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC0LF_1LF0RG_1LC1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC0RF_1RF0LG_1RC1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RF_1LB0RF_0LA1LA_0RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LF_1RB0LF_0RA1RA_0LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6831_10 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0LG_1LD1LE_0RF1LC_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0RG_1RD1RE_0LF1RC_1LB1LF_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_11 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD1LG_0LE0RE_1LB1LF_1RA---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD1RG_0RE0LE_1RB1RF_1LA---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_12 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD1LE_0RG0RC_1LF0RA_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD1RE_0LG0LC_1RF0LA_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_13 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD1LE_0RG0RC_1LF0RC_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD1RE_0LG0LC_1RF0LC_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_14 : ~halts (TM_from_str "1RB0LC_0LA1LC_1LD1RE_1LA1RF_1LB0RF_---1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RC_1RD1LE_1RA1LF_1RB0LF_---1LG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6831_15 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LF_1LA1LC_1LD0RE_1LG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RF_1RA1RC_1RD0LE_1RG---_1RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6831_16 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LF_1LA1LC_1LD0RE_1LG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RF_1RA1RC_1RD0LE_1RG---_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_17 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1RD_1RC0RC_1LG0RF_0RA1RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RE1LD_1LC0LC_1RG0LF_0LA1LE_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6831_18 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LD1LB_1RE1LB_0RF0LA_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_0RD1RB_1LE1RB_0LF0RA_0LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6831_19 : ~halts (TM_from_str "1RB0LC_0LC1RG_0RD1LB_0LE0RG_1LF---_1RD0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_0LD1RB_0RE0LG_1RF---_1LD0RA_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_20 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LE0LG_1LA0LF_0RD1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1LB_0RE0RG_1RA0RF_0LD1RC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_21 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LE0LG_1LA0LF_1LA1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1LB_0RE0RG_1RA0RF_1RA1RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_22 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LE1LG_1LA0LF_1LA1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1LB_0RE1RG_1RA0RF_1RA1RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_23 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LD1LA_0RG1LB_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RD1RA_0LG1RB_1LA0RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6831_24 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LD1LA_1RG0RF_1RA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RD1RA_1LG0LF_1LA0RF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
