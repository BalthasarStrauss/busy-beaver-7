(* CTL7D_4332.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4332) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_---0LD_0LE0LE_1LF1LB_1RB1LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_---0RD_0RE0RE_1RF1RB_1LB1RE_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_---1RD_1LA1RD_0LF0LA_0LG0LB_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_---1LD_1RA1LD_0RF0RA_0RG0RB_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_02 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_0RE0LD_0LB1RF_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_0LE0RD_0RB1LF_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_03 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0LE_1LE1RG_1RB0LA_---1LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0RE_1RE1LG_1LB0RA_---1RC_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD1RD_0LE0RG_1LB1LA_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD1LD_0RE0LG_1RB1RA_---1RG_0RB0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_06 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1RC_---0LE_1RE0LF_1LA1LC_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD1LC_---0RE_1LE0RF_1RA1RC_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_07 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_0LE0RF_1RD1LA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_0RE0LF_1LD1RA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_08 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RA_0LE0LG_0LF1LE_1RC0LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LA_0RE0RG_0RF1RE_1LC0RA_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1LA1RE_0LG1LC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0RA_1RE---_1RA1LE_0RG1RC_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4332_10 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RA_0LD1LE_1RA0LG_---1RB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD0LA_0RD1RE_1LA0RG_---1LB_0RE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_11 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1RB_1RE0LF_1LA1RD_1RD0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1LB_1LE0RF_1RA1LD_1LD0RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4332_12 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LE1RE_0LA1LE_1LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RE1LE_0RA1RE_1RG0LC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_13 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RA_1LE0LG_---1LB_1LD0LA_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD1LA_1RE0RG_---1RB_1RD0RA_1RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_14 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RG0RD_1LE0LE_0RA0LD_0LE---_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LG0LD_1RE0RE_0LA0RD_0RE---_0LB1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4332_15 : ~halts (TM_from_str "1RB1LF_1LC---_1RC0LD_0LC1RE_1LF0LA_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LC0RD_0RC1LE_1RF0RA_1LG0RE_0LA0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_16 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB0RE_1RB1LA_1LG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB0LE_1LB1RA_1RG---_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4332_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RE1RD_1RC0LG_---1LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LE1LD_1LC0RG_---1RG_1LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_18 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_1RE1RD_1LA0RC_---0LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_1LE1LD_1RA0LC_---0RG_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_19 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RF_1LE1RB_0LA1RC_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LF_1RE1LB_0RA1LC_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_20 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RE_0LA1LD_1LE0RD_1LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0LE_0RA1RD_1RE0LD_1RD0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_21 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD1RG_1LA1LD_1RC1LA_---0LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD1LG_1RA1RD_1LC1RA_---0RE_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_22 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_---0LE_1LF0LE_1LG0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_---0RE_1RF0RE_1RG0RA_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_23 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RA_1RE0LD_1LC0RC_1LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LA_1LE0RD_1RC0LC_1RD0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4332_24 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RA0LD_1RE0LA_1RF0RG_0RC---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LG_1LA0RD_1LE0RA_1LF0LG_0LC---_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
