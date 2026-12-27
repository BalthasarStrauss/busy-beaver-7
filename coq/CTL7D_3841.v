(* CTL7D_3841.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3841) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD0LB_1LE1LC_1LA0LF_1LG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD0RB_1RE1RC_1RA0RF_1RG---_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_01 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---1LG_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LE1LD_0LC1LF_0RD1RG_1LA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RE1RD_0RC1RF_0LD1LG_1RA---_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_1LE1LC_1LF0LB_0RA---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RB_1RE1RC_1RF0RB_0LA---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE1RD_1RA0RC_0LF1LF_0LD0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RE1LD_1LA0LC_0RF1RF_0RD0RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE0LD_1LC0RG_1LF1LC_1LG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE0RD_1RC0LG_1RF1RC_1RG---_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3841_06 : ~halts (TM_from_str "1RB1RC_1RC0LB_0RD0RE_1LE0RF_1LB1RE_1RG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0LD0LE_1RE0LF_1RB1LE_1LG1RE_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_07 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RE0LE_1RB0LD_1RA1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LE0RE_1LB0RD_1LA1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_08 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0LB_1LE0LE_1RF0LD_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD0RB_1RE0RE_1LF0RD_1LF0LA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_09 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RA_1RE1LF_1RF1LE_0RG0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LA_1LE1RF_1LF1RE_0LG0RG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_10 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0LF_1LE0RB_1RA1LB_1RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD0RF_1RE0LB_1LA1RB_1LB0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3841_11 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD0RB_1LE1RF_0LA0LE_0RE1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD0LB_1RE1LF_0RA0RE_0LE1LF_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_12 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1RE_0RA1LA_0LG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1LE_0LA1RA_0RG1LF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_13 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LD0LD_1RE0LC_1LF0RG_0LE1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1RD0RD_1LE0RC_1RF0LG_0RE1LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_14 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_0RF1RE_---1RD_1RG0RB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_0LF1LE_---1LD_1LG0LB_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_15 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE1LD_1RB1LC_0LA0LF_1RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RE1RD_1LB1RC_0RA0RF_1LB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_16 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LD_1LC0RE_1RA0LF_0LG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RD_1RC0LE_1LA0RF_0RG---_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_17 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LA0LB_1LF0RE_1LA1RB_1LG0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RA0RB_1RF0LE_1RA1LB_1RG0LC_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_18 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_1RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_1LB0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_19 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LE1LD_0RE0LC_1LG0RF_---0LC_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RE1RD_0LE0RC_1RG0LF_---0RC_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_20 : ~halts (TM_from_str "1RB1RD_1LC1RE_---0LD_0RE1LG_1LF1RA_1RA0RD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_---0RD_0LE1RG_1RF1LA_1LA0LD_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_21 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD0LC_0LE0LD_0RF1RG_1RF0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD0RC_0RE0RD_0LF1LG_1LF0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_22 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA1LC_0RC1LE_1RD0LE_---1RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LA1RC_0LC1RE_1LD0RE_---1LG_0LD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3841_23 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA0LE_1LC1RF_1LG1RF_0RA---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RA0RE_1RC1LF_1RG1LF_0LA---_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3841_24 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_1LF0LE_---0LC_0LA0LG_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD1LB_1RF0RE_---0RC_0RA0RG_0RF0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
