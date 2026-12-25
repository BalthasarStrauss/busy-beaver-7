(* CTL7D_771.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 771) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF0LD_0LE1RC_1RA0LF_1LE0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF0RD_0RE1LC_1LA0RF_1RE0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_771_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1LD_0RE---_0RB1LC_1LG0LF_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1RD_0LE---_0LB1RC_1RG0RF_1RA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_771_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1RD_0RB1LE_---0LD_1LG0LF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1LD_0LB1RE_---0RD_1RG0RF_1RA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC1LB_1RF0LA_1RA---_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC1RB_1LF0RA_1LA---_0RF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE---_1LF0LG_1RB1LC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE---_1RF0RG_1LB1RC_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_1LE1RF_1RC1LC_---0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_1RE1LF_1LC1RC_---0RG_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RB0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LB0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LB_0LF1LC_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_0RE0RB_0RF1RC_0LG---_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0RE0LB_1RC1LF_1RF0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_0LE0RB_1LC1RF_1LF0LD_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1LE0LB_1LF0LG_1RA---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1RE0RB_1RF0RG_1LA---_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LB_0LF0RD_1RC0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RB_0RF0LD_1LC0LF_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_1RE1LF_1RF0LE_0RA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_1LE1RF_1LF0RE_0LA---_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_771_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LC_0LE0RC_1RF0LC_1RA---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RC_0RE0LC_1LF0RC_1LA---_0LE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_771_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0LB0LD_0RF0LB_0LA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0RB0RD_0LF0RB_0RA1LF_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LC---_0LF0LC_1LA1RB_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RC---_0RF0RC_1RA1LB_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LC_0LC0LE_0RB0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RC_0RC0RE_0LB0RB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_771_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1LD_0LE---_1LB0LF_1RE1RF_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF1RD_0RE---_1RB0RF_1LE1LF_0RA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1RD_---0RE_1LF1RE_0LG0LB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF1LD_---0LE_1RF1LE_0RG0RB_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LF_1RB0LF_0LC1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RF_1LB0RF_0RC1LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA1LD_1LE---_1LF1LB_0RE0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA1RD_1RE---_1RF1RB_0LE0RE_1RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_771_23 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE0LD_1LE0LF_0RD1LB_1LG---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE0RD_1RE0RF_0LD1RB_1RG---_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_771_24 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG1RB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RG1LB_1RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
