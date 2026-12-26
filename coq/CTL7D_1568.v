(* CTL7D_1568.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1568) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_00 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA0LB_0RE1LF_1RG0LF_0RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA0RB_0LE1RF_1LG0RF_0LA0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_01 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA0LB_1LE1RG_---0LF_1LA1LB_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA0RB_1RE1LG_---0RF_1RA1RB_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_02 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA0LD_1LB1RE_0RA0LF_---1LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA0RD_1RB1LE_0LA0RF_---1RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1568_03 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD0LB_1RE0RA_1RB0RF_1LB0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LD0RB_1LE0LA_1LB0LF_1RB0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_04 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD1LB_0RE0LE_1RF0LE_0RG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LD1RB_0LE0RE_1LF0RE_0LG---_0LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_05 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD1LB_0RE0LE_1RF0LE_0RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LD1RB_0LE0RE_1LF0RE_0LG---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_06 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE0RA_1LB0LB_---1RF_0RE1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LE0LA_1RB0RB_---1LF_0LE1LG_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1568_07 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE0RD_0LF0RE_1LF1RG_1LB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LE0LD_0RF0LE_1RF1LG_1RB1RE_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_08 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1LB0RF_1RD0RB_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1RB0LF_1LD0LB_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_09 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1LB0RF_1RD1RD_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1RB0LF_1LD1LD_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LF1RA_1RE0LG_1RC0RD_---0LD_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1RF1LA_1LE0RG_1LC0LD_---0RD_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_11 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LB0RF_1RB1RD_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA0RB_1RB0LF_1LB1LD_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA1LB_0RC0RA_0LF1RG_0LB1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA1RB_0LC0LA_0RF1LG_0RB1RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_13 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_0RB0RA_1LF1RE_---1LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0RB_0LB0LA_1RF1LE_---1RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_14 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_1RA0RC_1LF1LE_1RD1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0RB_1LA0LC_1RF1RE_1LD1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_15 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0RA_1LB1RC_0LF0LB_0LD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0LA_1RB1LC_0RF0RB_0RD0RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_16 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0RA_1LB1RC_0LF0LB_0LD1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0LA_1RB1LC_0RF0RB_0RD1RG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_17 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RF1RA_1LB0RF_0RA0LB_1LG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LF1LA_1RB0LF_0LA0RB_1RG1LC_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_18 : ~halts (TM_from_str "1RB1RD_1LC1LF_---1RA_1LE0RG_0LF1LB_1RB1LD_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_---1LA_1RE0LG_0RF1RB_1LB1RD_0LC1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1568_19 : ~halts (TM_from_str "1RB1RD_1LC1LF_---1RA_1LE1RG_0LA1LB_0LG0LE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_---1LA_1RE1LG_0RA1RB_0RG0RE_0LD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_20 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LA1LD_0RE0LG_---0RB_1RE1LB_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RA1RD_0LE0RG_---0LB_1LE1RB_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_21 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_0RE1RD_1RC1RE_0LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_0LE1LD_1LC1LE_0RG1RB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_22 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_1RE0RG_1RC0LA_0LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_1LE0LG_1LC0RA_0RC1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_23 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_1RE0RG_1RC0LA_0LC1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_1LE0LG_1LC0RA_0RC1RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1568_24 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_1RE1RF_1RA1LB_0LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_1LE1LF_1LA1RB_0RC1LG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
