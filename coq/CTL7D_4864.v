(* CTL7D_4864.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4864) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4864_00 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LA_---0LE_1LF1LA_0LG0RB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RA_---0RE_1RF1RA_0RG0LB_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_01 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_0RG0LD_0RG---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_0LG0RD_0LG---_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_02 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RE_1LG0RC_1LF0LD_1LA---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD0LE_1RG0LC_1RF0RD_1RA---_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4864_03 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA1RG_1LC0RD_0RC1LF_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA1LG_1RC0LD_0LC1RF_1RA0RF_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LG0RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LG1LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_06 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RF_1RA1LC_1LF1RA_0LG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LF_1LA1RC_1RF1LA_0RG0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_07 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RG_1RA1LC_1LF0RF_0LD1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LG_1LA1RC_1RF0LF_0RD1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_08 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE0LC_1RF0LC_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE0RC_1LF0RC_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4864_09 : ~halts (TM_from_str "1RB0RE_0LC0LA_0LD1LD_1LA0LF_1RF1LG_1RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RA_0RD1RD_1RA0RF_1LF1RG_1LG0LA_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_10 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LD1RC_0RA0LB_1RD1RG_1LB1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RD1LC_0LA0RB_1LD1LG_1RB1RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4864_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LC_1RA0LE_0RD1LF_0LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RD1RC_1LA0RE_0LD1RF_0RG---_1LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_12 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RB1LD_1LE0LC_1RA0LD_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1LB1RD_1RE0RC_1LA0RD_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_13 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LC_1RA0LB_0RG1RF_1LB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD1RC_1LA0RB_0LG1LF_1RB0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_14 : ~halts (TM_from_str "1RB0RE_0RC0LA_1RD1RF_1LA1RB_1LF1RE_1RG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1LD1LF_1RA1LB_1RF1LE_1LG1RD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_15 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0LA_1LA0LF_0LD1LE_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0RA_1RA0RF_0RD1RE_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4864_16 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA1LE_0LD0LC_0RG1RF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA1RE_0RD0RC_0LG1LF_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_17 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD0LA_0LE0RA_1LF1RE_1RF0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD0RA_0RE0LA_1RF1LE_1LF0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_18 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_1LE0LD_0RG0LF_1LD0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LA_1RE0RD_0LG0RF_1RD0RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_19 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1RC_1LE0LA_1RB1LF_0LC1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1LC_1RE0RA_1LB1RF_0RC1RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_20 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1RC_1LE0LA_1RB1LF_0LC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_0RD1LC_1RE0RA_1LB1RF_0RC1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_21 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1RC1LB_0LG0RF_---1RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1LC1RB_0RG0LF_---1LA_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_22 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RD0LB_1LF0RE_1RA0RE_1LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LD0RB_1RF0LE_1LA0LE_1RB0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_23 : ~halts (TM_from_str "1RB0RE_1LC0LE_---1LD_0RE0LF_1LB1RA_1LD1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_---1RD_0LE0RF_1RB1LA_1RD1RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4864_24 : ~halts (TM_from_str "1RB0RE_1LC0LE_---1LD_0RE0LF_1RA1RA_1LD1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_---1RD_0LE0RF_1LA1LA_1RD1RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
