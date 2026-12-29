(* CTL7D_6462.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA0LG_0LD0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA0RG_0RD0LF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_01 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1LG0RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1RG0LA_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LE_1RB1RB_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RE_1LB1LB_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RG0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LG0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA1LE_1RB0RE_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA1RE_1LB0LE_0RC1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RC1RD_1RA0LE_1RC1LD_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_06 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1RF_0LE1LF_0RE1RC_1LA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1LF_0RE1RF_0LE1LC_1RA0LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_1RE1LF_1LC0RB_0LE1LA_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_1LE1RF_1RC0LB_0RE1RA_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LF_1LE---_1RF0RB_1LB1LA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD1RF_1RE---_1LF0LB_1RB1RA_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0LD_1RA0RF_0RD0RE_0LF0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0RD_1LA0LF_0LD0LE_0RF0LA_---1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6462_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE1LD_1LE0LE_1LA0LC_1RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE1RD_1RE0RE_1RA0RC_1LA0LE_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_11 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LF_1RE1RB_1LC1RD_0LF0LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RF_1LE1LB_1RC1LD_0RF0RA_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_12 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0RC_1LD1LE_1LF0RF_0LG0LA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD0LC_1RD1RE_1RF0LF_0RG0RA_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA0LD_1LE1RC_1LF1RG_0LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RA0RD_1RE1LC_1RF1LG_0RC0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_14 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LF_1LE---_0LE0RA_1LF1LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0LD1RF_1RE---_0RE0LA_1RF1RA_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6462_15 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LG_1LE1RF_0LE1RF_1RC---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0LD1RG_1RE1LF_0RE1LF_1LC---_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_16 : ~halts (TM_from_str "1RB0RC_0LB1RC_1RD0LF_1LE0RD_0RA0LB_1LF0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1LD0RF_1RE0LD_0LA0RB_1RF0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6462_17 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0RC_0RE1LA_1LF1RF_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_0LD0LC_0LE1RA_1RF1LF_0RF1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1LG_0RB0RF_0RD1LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1RG_0LB0LF_0LD1RD_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_19 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_0LD1RB_0RF0RE_0RC0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD---_0RD1LB_0LF0LE_0LC0RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_20 : ~halts (TM_from_str "1RB0RE_0LC1RA_0RA0LD_0LE0RD_1RF1LB_1LG1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0LA0RD_0RE0LD_1LF1RB_1RG1LG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_21 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LD0LC_1LE0LA_0RF1RB_1RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1RD0RC_1RE0RA_0LF1LB_1LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_22 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_0RA0LD_---1RA_0RG1RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RC_0LA0RD_---1LA_0LG1LB_0RA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_23 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RA0LE_1LF1LG_0RE1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LA0RE_1RF1RG_0LE1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6462_24 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_0RF0RG_1RG0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB---_0RE1RD_0LF0LG_1LG0RB_1LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
