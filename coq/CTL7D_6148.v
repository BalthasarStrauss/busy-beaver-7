(* CTL7D_6148.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6148) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_00 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LE1LD_1RA0RE_0RF0LB_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RE1RD_1LA0LE_0LF0RB_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_01 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RD0RC_1LE0LE_1LF1RA_0LB1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1LD0LC_1RE0RE_1RF1LA_0RB1RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA1LF_1RB1RF_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA1RF_1LB1LF_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_03 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD1RB_1LD0RE_0RD0LF_1LF0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD1LB_1RD0LE_0LD0RF_1RF0RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_04 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD---_1LE1LA_0RF0LG_0RD0RA_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LA_0RD---_1RE1RA_0LF0RG_0LD0LA_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6148_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD1LC_0RE0LC_0RA1RE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RD1RC_0LE0RC_0LA1LE_---1LG_1LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_1LE1LB_0RA0LF_---0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RA_1RE1RB_0LA0RF_---0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RB_1LA1LF_0LE1RA_0RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LB_1RA1RF_0RE1LA_0LC0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_08 : ~halts (TM_from_str "1RB1LE_1LC0LA_---0RD_1LF0RE_1RD0LG_1RA1LA_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_---0LD_1RF0LE_1LD0RG_1LA1RA_0RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LG0LD_1LE---_0LF1LF_0LC0RA_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RG0RD_1RE---_0RF1RF_0RC0LA_1LB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_10 : ~halts (TM_from_str "1RB1LF_0LC---_0LA0RD_1RE0RF_0LE1LC_1LG0LB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_0RA0LD_1LE0LF_0RE1RC_1RG0RB_1LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6148_11 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RF1LD_0LE0LD_1RC---_1LB1RG_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LF1RD_0RE0RD_1LC---_1RB1LG_0LG1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_12 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RB_---1LE_1RB0RB_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LB_---1RE_1LB0LB_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_13 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LD_0RE0RA_1RF0RB_0LG---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RD_0LE0LA_1LF0LB_0RG---_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_14 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1LE1RD_0LF1LC_1LC---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1RE1LD_0RF1RC_1RC---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_15 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_0LE---_0RF1LE_0LF1LA_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0LB_0RE---_0LF1RE_0RF1RA_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_16 : ~halts (TM_from_str "1RB1LG_1LC1LB_1LA1RD_0LD1RE_0RF0RE_1LD1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1RA1LD_0RD1LE_0LF0LE_1RD1RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LB1LD_1RA1RE_0RG0RF_---1LA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RB1RD_1LA1LE_0LG0LF_---1RA_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6148_18 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LD_1LA1LC_1LG1RF_---0RE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RD_1RA1RC_1RG1LF_---0LE_0LB1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6148_19 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LD_1LA1LC_1LG1RF_---0RE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RD_1RA1RC_1RG1LF_---0LE_1RG0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_20 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE1LF_1LF0LA_1LG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE1RF_1RF0RA_1RG1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_21 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1RG_1LC0LA_1LE0RF_0RE0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1LG_1RC0RA_1RE0LF_0LE0RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6148_22 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD1LG_1LE1RE_0LE1RF_1RC---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LB_0LD1RG_1RE1LE_0RE1LF_1LC---_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_23 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB1LG_0LC1LF_1RF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_1LB1RG_0RC1RF_1LF0LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6148_24 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LF0RD_0RB1RD_1LF0LA_1LG0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0RF0LD_0LB1LD_1RF0RA_1RG0RE_---0LC") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
