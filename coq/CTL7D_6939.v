(* CTL7D_6939.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6939) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_00 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RC_1LE0LE_1RA1LE_---0RG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD1LC_1RE0RE_1LA1RE_---0LG_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6939_01 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RA_1LE0LE_1LG0RA_0RD---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LA_1RE0RE_1RG0LA_0LD---_1LC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_02 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD0RG_1LE0LD_1RF---_0RF1RA_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_1RD0LG_1RE0RD_1LF---_0LF1LA_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_03 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LA0RB_1LE0RG_0RF0LC_0RD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RA0LB_1RE0LG_0LF0RC_0LD1RC_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0LD_1LB1LE_1RA0LA_0RC---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE0RD_1RB1RE_1LA0RA_0LC---_0LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6939_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---0RB_0RG1RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE1RB_---0LB_0LG1LD_1LA0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_0RE1RD_0RA1RA_1LD0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RB_0LE1LD_0LA1LA_1RD0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_0RE1RD_0RA1RA_1RD0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RB_0LE1LD_0LA1LA_1LD0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1LA0RB_1RD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1RA0LB_1LD1LA_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6939_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RE0LF_1RA1RA_0LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LE0RF_1LA1LA_0RG0LB_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_10 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0RD_1LE1RD_1LG1LB_---0RC_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LA0LD_1RE1LD_1RG1RB_---0LC_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0RD_1LE1RD_1LG1LB_---0RC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LA0LD_1RE1LD_1RG1RB_---0LC_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LE_1LB0LC_0RG0RA_1RG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RE_1RB0RC_0LG0LA_1LG---_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RD_1LF1LE_1LF0LD_0RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LD_1RF1RE_1RF0RD_0LB1LG_---1LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_14 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0LA_1LE---_1LA1LF_1RA0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0RA_1RE---_1RA1RF_1LA0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_15 : ~halts (TM_from_str "1RB1RG_0LC0LE_---1LD_1LA0LD_1LB0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_---1RD_1RA0RD_1RB0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_16 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LC1LD_1LA0LD_1LC0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0RC1RD_1RA0RD_1RC0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_17 : ~halts (TM_from_str "1RB1RG_0LC0LE_0RD1LD_1LA0LB_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0LD1RD_1RA0RB_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_18 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RF1LD_1RD0RE_0RB1LB_1LC---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LF1RD_1LD0LE_0LB1RB_1RC---_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_19 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD0RF_1LD1RE_---1RB_0RC0LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD0LF_1RD1LE_---1LB_0LC0RA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6939_20 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE1LC_0LE1RC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1LE1RC_0RE1LC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6939_21 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RE0LD_1LE0LF_1RB0RC_---1LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LE0RD_1RE0RF_1LB0LC_---1RG_0RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6939_22 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LE0LD_1LB0RA_0RB1LF_---1RD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1RE0RD_1RB0LA_0LB1RF_---1LD_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6939_23 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RB_1LE0RA_1LF0LD_1RD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD0LB_1RE0LA_1RF0RD_1LD0RE_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6939_24 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LA_1RF0LB_0LD0RC_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RA_1LF0RB_0RD0LC_1LA0RA_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
