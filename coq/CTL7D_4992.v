(* CTL7D_4992.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4992) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4992_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF1LA_0RC0LE_1LD1LB_1RB1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LF1RA_0LC0RE_1RD1RB_1LB1LE_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_1LE1LA_1RC0RG_1LD1RF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_1RE1RA_1LC0LG_1RD1LF_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4992_02 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD0LC_1RE0LA_1LB1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD0RC_1LE0RA_1RB1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4992_03 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD0LC_1RE0LA_1LG1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD0RC_1LE0RA_1RG1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_04 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF0RD_0RE0LD_1RC1LB_1LA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RF0LD_0LE0RD_1LC1RB_1RA0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RE1LD_1LC0LA_0RB1RF_---0RB_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1LE1RD_1RC0RA_0LB1LF_---0LB_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4992_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1RE---_0LF1RF_1RE0RB_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1LE---_0RF1LF_1LE0LB_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_07 : ~halts (TM_from_str "1RB1LG_1LC1RE_---1LD_1LE1LG_1RF0LD_1RD0RA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_---1RD_1RE1RG_1LF0RD_1LD0LA_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4992_08 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LF0LD_1LA1LD_1RC1RE_1RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RF0RD_1RA1RD_1LC1LE_1LC0LA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4992_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RF1LD_1LA0RC_0LG1RF_---0RA_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LF1RD_1RA0LC_0RG1LF_---0LA_0RD1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4992_10 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RE1LD_1RC0LE_0LD1LA_1RB0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0LE1RD_1LC0RE_0RD1RA_1LB0LA_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_0LB1LE_1LA0RC_0RE---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LE1RD_0RB1RE_1RA0LC_0LE---_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4992_12 : ~halts (TM_from_str "1RB1LG_1LC1RG_---1LD_1LE0LF_0RD0RE_1LA0LC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_---1RD_1RE0RF_0LD0LE_1RA0RC_1LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RG0LE_0RF1LE_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LG0RE_0LF1RE_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_14 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RG0LE_0RF1LF_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LG0RE_0LF1RF_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_15 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RE1LE_1RB0LF_0LD1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LE1RE_1LB0RF_0RD1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_16 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RF1LE_1RB0LD_0LA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LF1RE_1LB0RD_0RA0RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_17 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RF1LE_1RB0LD_0LE0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LF1RE_1LB0RD_0RE0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_18 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RF1LE_1RB0LD_0LE0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LF1RE_1LB0RD_0RE0RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_19 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RF1LE_1RB0LD_0LE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LF1RE_1LB0RD_0RE1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_20 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RF1LE_1RB0LD_1LD0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LF1RE_1LB0RD_1RD0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_21 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RB_0RF1LE_1RF0LD_0LA0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0LB_0LF1RE_1LF0RD_0RA0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_22 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD0LC_1LE1RA_1LF1RF_1LC0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD0RC_1RE1LA_1RF1LF_1RC0RE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_23 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RF_1RB0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD0LF_1LB0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4992_24 : ~halts (TM_from_str "1RB1LG_1RC1LG_1LD0RG_---1LE_1RG1LF_0LB0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RG_1RD0LG_---1RE_1LG1RF_0RB0RD_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
