(* CTL7D_6853.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6853) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_00 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1LF_1RE0LF_1LB0RC_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1RF_1LE0RF_1RB0LC_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6853_01 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LD1LD_1LA0RE_0LF1LB_0LG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RD1RD_1RA0LE_0RF1RB_0RG---_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_02 : ~halts (TM_from_str "1RB1RA_0LC1RD_0LD1LC_1LE0LE_1LF0RG_0LG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_0RD1RC_1RE0RE_1RF0LG_0RG---_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_03 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC0LD_0RA0LE_1LF0LA_0RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC0RD_0LA0RE_1RF0RA_0LA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6853_04 : ~halts (TM_from_str "1RB1RA_0RC0LB_0RD0RA_0RE0RG_1LE1LF_1RE0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_0LD0LA_0LE0LG_1RE1RF_1LE0RA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_05 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LC1LD_0RA1LB_---0LF_0LG1LF_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RC1RD_0LA1RB_---0RF_0RG1RF_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_06 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD1RE_1RE1LF_0LF0RA_1LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD1LE_1LE1RF_0RF0LA_1RG1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RB_1LE1LD_0RA1LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LB_1RE1RD_0LA1RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_08 : ~halts (TM_from_str "1RB1RA_0RC1LC_1RD0RG_1LE0LE_1RA1LF_0LE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RC_1LD0LG_1RE0RE_1LA1RF_0RE1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_09 : ~halts (TM_from_str "1RB1RA_1LB0RC_0RG0RD_1RE0LE_1LF1LE_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0LC_0LG0LD_1LE0RE_1RF1RE_0LG1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_10 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1RE_0RA1LD_0RF0LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1LE_0LA1RD_0LF0RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_11 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LG0RE_0RF0LE_0RG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RG0LE_0LF0RE_0LG---_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_12 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RF0LE_0LG1RD_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LF0RE_0RG1LD_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_13 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_0LG0LC_1RA0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_0RG0RC_1LA0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_14 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_0LG1LA_0RF0LC_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_0RG1RA_0LF0RC_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_15 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_0LG1RA_---0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_0RG1LA_---0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_16 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_0RG1RA_0RB0LF_0LE1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_0LG1LA_0LB0RF_0RE1LD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RC_0RB1LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LC_0LB1RG_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6853_18 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RD0LB_0LF1RE_0RA---_0LG0RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LD0RB_0RF1LE_0LA---_0RG0LE_0RC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LC1LD_1RA0RE_0LG1LA_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RC1RD_1LA0LE_0RG1RA_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_20 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LC1LD_1RA0RE_1LB1LA_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RC1RD_1LA0LE_1RB1RA_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_21 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RA1LB_0LF1RE_1LG0RD_0LC---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RD_0LA1RB_0RF1LE_1RG0LD_0RC---_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_22 : ~halts (TM_from_str "1RB1RA_1LC1LE_---0LD_1RE0LA_0RF1LB_0RG1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_---0RD_1LE0RA_0LF1RB_0LG1LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_23 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LD1LB_0RE---_0LC0RA_0LE1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RD1RB_0LE---_0RC0LA_0RE1LG_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6853_24 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RB0LD_1RE0LF_0RC0RA_0LG1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0LB0RD_1LE0RF_0LC0LA_0RG1RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
