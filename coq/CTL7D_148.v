(* CTL7D_148.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 148) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_00 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RF_1LE0LE_1LB1LA_0RC1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD1LF_1RE0RE_1RB1RA_0LC1RB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_0LB0RE_0LA1LD_0RF1RE_1LC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_0RB0LE_0RA1RD_0LF1LE_1RC1LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RB_1RF1LE_0LA1LB_1RB---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0LB_1LF1RE_0RA1RB_1LB---_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_03 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD1RE_1LB1RB_1RD0RA_0LA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD1LE_1RB1LB_1LD0LA_0RA1RB_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_04 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RB_---1LE_0LA1LB_1RA1LE_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LB_---1RE_0RA1RB_1LA1RE_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_148_05 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1RE_1LB0RF_1LF0RF_1RG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1LE_1RB0LF_1RF0LF_1LG0RA_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_148_06 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1RE_1LB0RF_1LF1RG_---0LA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1LE_1RB0LF_1RF1LG_---0RA_1RB1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_07 : ~halts (TM_from_str "1RB1LG_1RC0LG_1LD0RF_0LE1LD_1LB1LA_0RF0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1RD0LF_0RE1RD_1RB1RA_0LF0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_08 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RB_0RA1LE_0LD0LF_1LA---_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LB_0LA1RE_0RD0RF_1RA---_0LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1LF_1LE0LF_1LA0LD_1LD1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD1RF_1RE0RF_1RA0RD_1RD1RA_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1LF_1LE0LF_1RC0LD_1LD1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD1RF_1RE0RF_1LC0RD_1RD1RA_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_11 : ~halts (TM_from_str "1RB1LG_1RC0RD_0RD0RC_1RE0RF_1LF0LF_1LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0LD0LC_1LE0LF_1RF0RF_1RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_148_12 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB0RB_1RE1LD_---0RF_1LG1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RB0LB_1LE1RD_---0LF_1RG1RA_0RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_148_13 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB0RB_1RE1LD_---0RF_1RG1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RB0LB_1LE1RD_---0LF_1LG1RA_0RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_14 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LD_1LA0LC_0RF1LE_0LB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RD_1RA0RC_0LF1RE_0RB0LD_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_148_15 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LD_1RA1LC_0RF1LF_1RD0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RD_1LA1RC_0LF1RF_1LD0LC_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_16 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1RE_1LF0RC_0RD0RA_0LA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1LE_1RF0LC_0LD0LA_0RA0RC_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_17 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD1LE_0LE0LA_1RB1RF_1LD1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD1RE_0RE0RA_1LB1LF_1RD1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_18 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD0LD_0LE0LF_1LF1LC_0LB0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1LD0RD_0RE0RF_1RF1RC_0RB0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_19 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD0RF_---0LE_0LA1LE_1RB0RA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RD0LF_---0RE_0RA1RE_1LB0LA_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_20 : ~halts (TM_from_str "1RB1LG_1RC1RA_1RD0RA_1RE0LG_1LF---_0LG1LB_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1LD0LA_1LE0RG_1RF---_0RG1RB_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_21 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RB_0LF0LE_0LA1LC_0RB---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LB_0RF0RE_0RA1RC_0LB---_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_22 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RB_0LF0LE_0LA1LC_1RB---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LB_0RF0RE_0RA1RC_1LB---_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_23 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RD_1LF0LE_0RA1LC_0LA---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LD_1RF0RE_0LA1RC_0RA---_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_148_24 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
