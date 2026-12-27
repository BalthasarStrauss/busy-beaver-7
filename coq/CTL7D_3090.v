(* CTL7D_3090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3090) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3090_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LC1LB_1LA0RC_1LG0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA1LE_0RC1RB_1RA0LC_1RG0RC_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_01 : ~halts (TM_from_str "1RB1LD_1RC1RA_0RD0RA_0LE0LF_1RD1LE_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0LD0LA_0RE0RF_1LD1RE_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA0RA_0LF0LE_1LF0LB_0RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RA0LA_0RF0RE_1RF0RB_0LB0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3090_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD0RD_1RG1LE_1RF1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RD0LD_1LG1RE_1LF1RF_0RA0RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_04 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD0RF_1LA1LE_1RG0RF_0RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD0LF_1RA1RE_1LG0LF_0LG1LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_05 : ~halts (TM_from_str "1RB1LD_1RC1RD_1RD---_1LE1RF_1RG1LA_1RG0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1LD---_1RE1LF_1LG1RA_1LG0RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RD_1LA0LE_0RG1LA_0RC0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD0LD_1RA0RE_0LG1RA_0LC0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_07 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1LC_1LA0RC_1LF0LG_1LG0LE_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LD1RC_1RA0LC_1RF0RG_1RG0RE_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_08 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD1LC_1RE1RA_1RF0LA_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1RD1RC_1LE1LA_1LF0RA_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_09 : ~halts (TM_from_str "1RB1LE_0LC1LA_1RD1LC_1LB0RC_0LG0LF_1RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_1LD1RC_1RB0LC_0RG0RF_1LB1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_10 : ~halts (TM_from_str "1RB1LE_0LC1LG_0RE1RD_1RC0RC_1LF0LG_1RB---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RG_0LE1LD_1LC0LC_1RF0RG_1LB---_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_11 : ~halts (TM_from_str "1RB1LE_0LC1RG_1RD1LC_1RE1LE_0RF0LD_---1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_1LD1RC_1LE1RE_0LF0RD_---1LA_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RC_1LE0LA_1LF0LD_1LG1LE_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD1LC_1RE0RA_1RF0RD_1RG1RE_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1RE1LA_1LF0LF_1RC0LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1LE1RA_1RF0RF_1LC0RA_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_1LA0RB_1RF0LA_0LE0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_1RA0LB_1LF0RA_0RE0RG_1RC1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_15 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LE0LF_1LF1RC_0LG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LE_1RE0RF_1RF1LC_0RG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_16 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_1RE---_1LF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_1LE---_1RF0RA_1LA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_17 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RF_1LA1RG_0LA0RF_0LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0LF_1RA1LG_0RA0LF_0RA0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_18 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA---_1LB0LA_0RB1RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA---_1RB0RA_0LB1LG_1LF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_19 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RA_1LE0RB_1RG0LF_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1LA_1RE0LB_1LG0RF_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3090_20 : ~halts (TM_from_str "1RB1LE_0RC1LA_0LD0RF_1RE1RB_1LB0LG_1RG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0RD0LF_1LE1LB_1RB0RG_1LG1LC_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_21 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LA_1LD0RE_1LG1RF_0RC0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RA_1RD0LE_1RG1LF_0LC0RB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_22 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RF_0LA0LB_1RD0RF_1RG1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LF_0RA0RB_1LD0LF_1LG1RE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_23 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LE_1RE0RG_0LB0LC_1RF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RE_1LE0LG_0RB0RC_1LF1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3090_24 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LG_1RE0RD_0LB0LC_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RG_1LE0LD_0RB0RC_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
