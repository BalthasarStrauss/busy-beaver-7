(* CTL7D_6775.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6775) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6775_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RF_1LE1RD_0LA1LE_1RA1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LF_1RE1LD_0RA1RE_1LA1RB_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_01 : ~halts (TM_from_str "1RB0LF_1RC1LC_0LD0RE_---1LE_1RA1LB_0RA1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0RD0LE_---1RE_1LA1RB_0LA1RG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0LA_1RE0LG_1RF1RA_1LC0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0RA_1LE0RG_1LF1LA_1RC0LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RB_1LC0LE_1LA1LB_0RC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LB_1RC0RE_1RA1RB_0LC0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RB_1RE0LE_1LA1LB_0RC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LB_1LE0RE_1RA1RB_0LC0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_05 : ~halts (TM_from_str "1RB0LG_0LC0LD_0LF1LD_1RE0LB_0RE1RA_1LA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_0RF1RD_1LE0RB_0LE1LA_1RA1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_06 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RG1RD_1LB---_1RF1LA_0RF1RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_0LG1LD_1RB---_1LF1RA_0LF1LC_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6775_07 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RE0RD_0LB---_1RF1RG_1LA0RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RF_1LE0LD_0RB---_1LF1LG_1RA0LE_1RB1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6775_08 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1RD_1LE0LA_1RE0LF_1LD1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1LD_1RE0RA_1LE0RF_1RD1RA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1RD_1RE1RB_1LF1RD_1LG1LA_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_---1LD_1LE1LB_1RF1LD_1RG1RA_0LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LA---_0RF0RC_1LB1RF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0RD_1RA---_0LF0LC_1RB1LF_0LF0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_11 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE0LD_1LC0LG_1RA1LD_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE0RD_1RC0RG_1LA1RD_0LA0RD_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_12 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RD1LC_0RF0LB_0RD1RE_1LF1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1LD1RC_0LF0RB_0LD1LE_1RF1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LE_0LE1LE_1RF1LD_0RF1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RE_0RE1RE_1LF1RD_0LF1RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_14 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RA_0LE0RA_1LC1LF_1LE---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0LA_0RE0LA_1RC1RF_1RE---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_15 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_16 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RF_0RD1LE_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LF_0LD1RE_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_17 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RF_0RD1LE_0RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LF_0LD1RE_0LG---_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_18 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RF_0RD1RF_0RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LF_0LD1LF_0LG---_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_19 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RF_0RD1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LF_0LD1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_20 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RE0LD_1RE1LA_0RE1RF_0RG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LE0RD_1LE1RA_0LE1LF_0LG---_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_21 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_1RE1LG_1RC0RE_1LA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_1LE1RG_1LC0LE_1RA0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6775_22 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LG0LD_1RE0LD_0RE0RF_1RC---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RG0RD_1LE0RD_0LE0LF_1LC---_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6775_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RG0LD_1LE0RE_0LF0LC_1LA---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LG0RD_1RE0LE_0RF0RC_1RA---_0RA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6775_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RA0LD_1LE1LA_0LF0LA_1LB---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LA0RD_1RE1RA_0RF0RA_1RB---_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
