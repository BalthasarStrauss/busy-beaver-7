(* CTL7D_2539.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2539) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_00 : ~halts (TM_from_str "1RB1LB_1LC0LD_---1RA_1LE0LG_1RF1LE_1LA0RE_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---1LA_1RE0RG_1LF1RE_1RA0LE_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_01 : ~halts (TM_from_str "1RB1LB_1LC0LD_---1RA_1LE0LG_1RF1LE_1LG0RE_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---1LA_1RE0RG_1LF1RE_1RG0LE_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_02 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_03 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA1LD_0LB1LD_0RA1RF_---0RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA1RD_0RB1RD_0LA1LF_---0LG_1RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_04 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LE0RB_0RB0RC_1LG0LF_0LA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RE0LB_0LB0LC_1RG0RF_0RA---_1LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_05 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0RG_1LE0RE_1RF0LA_---1LA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0LG_1RE0LE_1LF0RA_---1RA_0RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LE1RF_0LD0RD_1LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LE_1RE1LF_0RD0LD_1RA1LG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RA_0RE1RG_1LF0LE_0LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LA_0LE1LG_1RF0RE_0RA0RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_08 : ~halts (TM_from_str "1RB1LB_1RC0LG_0RD0RE_0LE0LA_1RF0RG_1LA---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0LD0LE_0RE0RA_1LF0LG_1RA---_1RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_09 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD1LG_1LA0LB_1RF0LF_1RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD1RG_1RA0RB_1LF0RF_1LD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2539_10 : ~halts (TM_from_str "1RB1LB_1RC1LF_0LD1RE_1RB1LA_1LD0RC_0LG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_0RD1LE_1LB1RA_1RD0LC_0RG0RC_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1LB1RE_1RF0LF_0RD0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LG_1RB1LE_1LF0RF_0LD0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_12 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LG_0RD0LE_1LA---_1RB1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0RG_0LD0RE_1RA---_1LB1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1LE_---1RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1RE_---1LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2539_14 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LE_1RB1RC_---0LB_1LE0RG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1LD0RE_1LB1LC_---0RB_1RE0LG_0LD1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2539_15 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RD1LD_0LE0LC_0RF1LA_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RF_1LD1RD_0RE0RC_0LF1RA_1LG1LF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2539_16 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1RD_0RB0LD_1LA0LF_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LE1LD_0LB0RD_1RA0RF_0LA1LG_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_17 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LC_1RE0RC_1LF1RD_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RC_1LE0LC_1RF1LD_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_18 : ~halts (TM_from_str "1RB1LC_0RC1LF_1RD0LD_0RE1LG_1LA0LB_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1LD0RD_0LE1RG_1RA0RB_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_19 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LG_0LE1RF_0RA---_1RE0LC_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RG_0RE1LF_0LA---_1LE0RC_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RE_---0LD_1LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_21 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA0RA_1LF0LA_1RG---_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA0LA_1RF0RA_1LG---_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2539_22 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0RF0RC_0LA1LA_1RA1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0LF0LC_0RA1RA_1LA1LE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2539_23 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1LF_1RB0RE_1LF0RB_0LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1RF_1LB0LE_1RF0LB_0RA1RG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2539_24 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_0LB1LC_0RF1RA_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_0RB1RC_0LF1LA_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
