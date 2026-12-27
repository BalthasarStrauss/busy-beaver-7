(* CTL7D_2580.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2580) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LG_1LA0RE_0RD0LC_---0RB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RG_1RA0LE_0LD0RC_---0LB_1LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_1RA0LD_1LG0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_1LA0RD_1RG0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1LC_1LE0RE_1RF0LC_---0RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1RC_1RE0LE_1LF0RC_---0LG_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_03 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0LD_0RE0LA_1LF1RC_1RG0RE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LA0RD_0LE0RA_1RF1LC_1LG0LE_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF0LG_1LD0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF0RG_1RD0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_0RA0RE_0LF0LA_0RA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_0LA0LE_0RF0RA_0LA0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_---1RA_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_---1LA_0LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD1RC_1LA0RA_0LB1LF_---0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD1LC_1RA0LA_0RB1RF_---0RG_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_08 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LB_0RA1RE_0RF1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LD0RB_0LA1LE_0LF1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2580_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1RE0RG_0RF0RA_1LD0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1LE0LG_0LF0LA_1RD0RF_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_10 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LG1LD_1LE---_1RE1LB_0RA0RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RG1RD_1RE---_1LE1RB_0LA0LB_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_11 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RD_1LD0RA_0RF0LA_1LG1RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LD_1RD0LA_0LF0RA_1RG1LF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LA1RD_---1LF_0LG0LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LF_1RA1LD_---1RF_0RG0RA_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2580_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RE_1RE1LA_1RF0RG_---1LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LE_1LE1RA_1LF0LG_---1RD_0RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD---_1RD0RA_0LF1LA_1RG1LF_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD---_1LD0LA_0RF1RA_1LG1RF_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_15 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LC1RD_---1LA_1RF0LE_1LG0RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RC1LD_---1RA_1LF0RE_1RG0LA_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_16 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_1LF0LA_0LC0LG_1RB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RF0RA_0RC0RG_1LB1RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_17 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_0LG0LA_0LF1LD_1LA0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_0RG0RA_0RF1RD_1RA0RF_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2580_18 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RF_0LA0RA_1LD0LE_0LG1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LF_0RA0LA_1RD0RE_0RG1LF_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LA_0RE0RC_1RF1LA_1RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RA_0LE0LC_1LF1RA_1LG0LB_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_20 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD1RG_1RE1RF_1RF1LC_1LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD1LG_1LE1LF_1LF1RC_1RA0RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_---0LA_0LF0LC_1LB1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_---0RA_0RF0RC_1RB1RG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2580_22 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RC_1LA0LE_1LF0RF_1LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LC_1RA0RE_1RF0LF_1RG0RB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2580_23 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_1RA0LE_1LB1LA_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LF_1LA0RE_1RB1RA_1LG0RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2580_24 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_1LC1RB_0RE1LC_0RG---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0RA_1RC1LB_0LE1RC_0LG---_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
