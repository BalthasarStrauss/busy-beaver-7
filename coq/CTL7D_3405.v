(* CTL7D_3405.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3405) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1RD1RC_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1LD1LC_1RA0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0LF_0RB1RD_1LC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0RF_0LB1LD_1RC0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE1LF_0RA1LF_---0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE1RF_0LA1RF_---0RG_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_1LC0LG_---0LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_1RC0RG_---0RA_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_04 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LC_1RE0LE_1RF0LA_0RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1RC_1LE0RE_1LF0RA_0LA1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LA1LD_1RE0LC_0RF0LF_---1RA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_0RA1RD_1LE0RC_0LF0RF_---1LA_0LC1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RB_1LA0LE_1RF1LF_0LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LB_1RA0RE_1LF1RF_0RC0RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3405_07 : ~halts (TM_from_str "1RB1LA_1RC0RC_0LD1LC_1RE1LD_1RG1RF_---0LC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0RD1RC_1LE1RD_1LG1LF_---0RC_1RA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1LE0LE_1RF0LB_0RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1LE_1RE0RE_1LF0RB_0LG0LC_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3405_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LC0RB_1RE1LG_---0RF_1LF0RD_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RC0LB_1LE1RG_---0LF_1RF0LD_0RA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3405_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_0LE1LD_1LF0RG_---0LA_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LE_0RE1RD_1RF0LG_---0RA_0LF0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_11 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_0LE1LC_1LA1LF_1RD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_0RE1RC_1RA1RF_1LD0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_12 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0LA_1LE0RF_1LC0LE_1RG---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1LD0RA_1RE0LF_1RC0RE_1LG---_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1LF_1LA1LE_1LD0LC_0RE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD1RF_1RA1RE_1RD0RC_0LE0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3405_14 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RF1LD_0RE1LA_---1LC_1RG1RF_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LF1RD_0LE1RA_---1RC_1LG1LF_0RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3405_15 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RF1LD_1RE1LA_---1LF_1RG1RF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LF1RD_1LE1RA_---1RF_1LG1LF_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_16 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LB_0RE0RF_1RA1RD_0RG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RB_0LE0LF_1LA1LD_0LG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_17 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LC_0RE0LB_1RF0LC_0LD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RC_0LE0RB_1LF0RC_0RD1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_18 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LC_0RE0LB_1RF0LC_0RA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RC_0LE0RB_1LF0RC_0LA1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_19 : ~halts (TM_from_str "1RB1LB_0LC1LE_1LF0RD_0RE0LC_1RC0LG_1LA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RE_1RF0LD_0LE0RC_1LC0RG_1RA1RC_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_20 : ~halts (TM_from_str "1RB1LB_0LC1LF_0LF1LD_1RE1RG_1RC0RD_---1LA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_0RF1RD_1LE1LG_1LC0LD_---1RA_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_21 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RB1LD_1LC0RA_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LB1RD_1RC0LA_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_22 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_23 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RE_0LA1LD_1RC0LG_---0RC_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LE_0RA1RD_1LC0RG_---0LC_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3405_24 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RF_1RE0RF_0LA0LB_1RD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1RD1LF_1LE0LF_0RA0RB_1LD1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
