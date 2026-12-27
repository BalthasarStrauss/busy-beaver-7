(* CTL7D_5414.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5414) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD1RG_0LE1LF_---1LF_1LB0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD1LG_0RE1RF_---1RF_1RB0RD_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_01 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RF_1LE1LD_0RA0LA_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LF_1RE1RD_0LA0RA_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1LG_1RE0LG_1LF0RD_---0LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1RG_1LE0RG_1RF0LD_---0RA_1RD0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_03 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RB_1RD0LE_1LF0RA_---1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LB_1LD0RE_1RF0LA_---1RG_1RA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RB0LB_1LE1RF_0RA0LE_0RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1LB0RB_1RE1LF_0LA0RE_0LG0LB_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_05 : ~halts (TM_from_str "1RB1LD_1LC1LF_0RA0LB_0LE---_1RC0RF_0LD1RG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_0LA0RB_0RE---_1LC0LF_0RD1LG_0LE1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_06 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA1LB_1RE1RC_---1RF_1RD0LB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA1RB_1LE1LC_---1LF_1LD0RB_0LD1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_07 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD0LE_1LB0RC_1LF0LA_---1RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD0RE_1RB0LC_1RF0RA_---1LG_0LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0LG_1LB1LF_1LB0RC_---1RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0RG_1RB1RF_1RB0LC_---1LE_0LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RB_0LA1RE_1LF0RC_---1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD1LB_0RA1LE_1RF0LC_---1RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LD1RG_---1LE_1LF0RB_1LG0LA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RD1LG_---1RE_1RF0LB_1RG0RA_1RB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_0LB1LA_0LA0RB_1LG0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LF_0RB1RA_0RA0LB_1RG0LG_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_12 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA1RF_0LC1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA1LF_0RC1RE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_13 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA1RF_0LC1RC_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA1LF_0RC1LC_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_14 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RB1LA_1LE1RF_0LC1LC_---1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1LB1RA_1RE1LF_0RC1RC_---1LG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_15 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RG_1LA1RA_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LG_1RA1LA_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5414_16 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA0RG_0RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5414_17 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA0LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA0RG_0RE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5414_18 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LC1RD_1LA1RF_0LD1LF_1LG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RC1LD_1RA1LF_0RD1RF_1RG0LD_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_19 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RF_1LA1LC_0LA0LG_1RD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0LF_1RA1RC_0RA0RG_1LD0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RE_1LA0LG_0LA0LD_1RB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LE_1RA0RG_0RA0RD_1LB0LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_21 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RE_1LA---_0LA0LF_1LA0LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LE_1RA---_0RA0RF_1RA0RB_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RG_1LA1LD_1LF1RF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LG_1RA1RD_1RF1LF_1RD0RD_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_23 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0LA_1LC0LF_1LB0RB_0LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0RA_1RC0RF_1RB0LB_0RG---_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5414_24 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1RC_0LA1RB_1LF1RE_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1LC_0RA1LB_1RF1LE_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
