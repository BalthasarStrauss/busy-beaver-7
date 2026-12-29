(* CTL7D_6804.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6804) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6804_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LC_1LA0RG_1RA1LF_---0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0RC_1RA0LG_1LA1RF_---0RG_1RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RD_1LA1LF_0LF1LC_1RA---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LD_1RA1RF_0RF1RC_1LA---_0RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LC1RD_1LA0RE_1LF1RG_1RD0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RC1LD_1RA0LE_1RF1LG_1LD0RD_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LG_1LD1LA_---0LF_0RG1LF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RG_1RD1RA_---0RF_0LG1RF_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LG_1LD1LA_---1RF_0LC0LB_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RG_1RD1RA_---1LF_0RC0RB_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0LB_1RE0LG_0LF0LD_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0RB_1LE0RG_0RF0RD_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD0RF_1LE---_0LA1LE_1LA1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD0LF_1RE---_0RA1RE_1RA1LG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6804_07 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RE1RD_1LA---_1RF0LG_0LG1RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LE1LD_1RA---_1LF0RG_0RG1LC_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_08 : ~halts (TM_from_str "1RB0LE_1LC---_0RG0RD_1RE1RD_0LA1RF_1LA0RC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LG0LD_1LE1LD_0RA1LF_1RA0LC_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_09 : ~halts (TM_from_str "1RB0LE_1LC0LA_1RE0RD_0RF1RC_1LB0RA_0RB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_1LE0LD_0LF1LC_1RB0LA_0LB0LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_10 : ~halts (TM_from_str "1RB0LE_1LC0LD_1LD0LC_0RE1LA_0LA1RF_0RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1RD0RC_0LE1RA_0RA1LF_0LF0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_11 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_1RE1LG_1LF1RE_---1RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_1LE1RG_1RF1LE_---1LB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6804_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RD1RC_1LF---_0RG0LF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LD1LC_1RF---_0LG0RF_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_1LC0RG_1LA1LG_1RA1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LA0RD_1RC0LG_1RA1RG_1LA1LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LC1LD_1RA1RB_---1RD_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RC1RD_1LA1LB_---1LD_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LC1LD_1RA1RB_1LB1RD_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RC1RD_1LA1LB_1RB1LD_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_17 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RE1RD_1RA1RC_1LA1LF_0RA0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LE1LD_1LA1LC_1RA1RF_0LA0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_18 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_0LD1RC_1LF0LG_1LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_0RD1LC_1RF0RG_1RA1RF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6804_19 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA0RE_1RG1LF_1LE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA0LE_1LG1RF_1RE1RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6804_20 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA1LE_1LD0LF_0LG---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA1RE_1RD0RF_0RG---_1LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_21 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD1RB_1LE1RG_0LB1LF_---1LA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LD1LB_1RE1LG_0RB1RF_---1RA_1LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_22 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1LA_1LD0RB_0LE1LF_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1RA_1RD0LB_0RE1RF_1RG0RF_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1LA_1LD0RB_1RC1LF_0LG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1RA_1RD0LB_1LC1RF_0RG0RF_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6804_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LE1LA_1LD0RB_---1LF_1RA0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RE1RA_1RD0LB_---1RF_1LA0RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
