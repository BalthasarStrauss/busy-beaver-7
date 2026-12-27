(* CTL7D_4752.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4752) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LA_1LE0RC_1LF1LE_0LG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RA_1RE0LC_1RF1RE_0RG0LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD1LE_1LG1RA_1RB0LF_1LE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD1RE_1RG1LA_1LB0RF_1RE0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB---_1RD1RE_1LF0LB_1LG0LF_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB---_1LD1LE_1RF0RB_1RG0RF_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_---0RE_0RG0LF_0RA1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RE_---0LE_0LG0RF_0LA1LG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LB0LD_1RD1RA_1RF1RG_1LA0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RB0RD_1LD1LA_1LF1LG_1RA0RB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4752_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD---_1LE1RE_0RF0LE_1RG1RB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD---_1RE1LE_0LF0RE_1LG1LB_1RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_06 : ~halts (TM_from_str "1RB1LE_1LC---_1LG1RD_0LD1RE_0RF0RE_1LD1LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RG1LD_0RD1LE_0LF0LE_1RD1RG_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_07 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_0LE0RF_1RD1LA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_---1RD_0RE0LF_1LD1RA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4752_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD---_1RE1RB_1LA1RD_1LG1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD---_1LE1LB_1RA1LD_1RG1LG_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4752_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LB1LD_1LA0RE_1LB0RF_1RE0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RB1RD_1RA0LE_1RB0LF_1LE0RF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4752_10 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0LA_1RE0RA_1RF0RB_0LG---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1LD0RA_1LE0LA_1LF0LB_0RG---_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_11 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD---_1LA1LE_1RA0LD_1RE0RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD---_1RA1RE_1LA0RD_1LE0LA_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_12 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1RE_0RC0LD_1LA1LE_0LE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1LE_0LC0RD_1RA1RE_0RE0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE1LD_0LE0LC_0RF1LG_0LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE1RD_0RE0RC_0LF1RG_0RG---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_14 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LB0LD_1LE1RA_1RA---_1LG1RE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RB0RD_1RE1LA_1LA---_1RG1LE_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_15 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_1LF1LE_1LD0LD_0RA0LF_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LG_1RF1RE_1RD0RD_0LA0RF_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_16 : ~halts (TM_from_str "1RB1RC_0LC---_1LE1LD_0RA1RD_1LG1LF_1LE0LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RE1RD_0LA1LD_1RG1RF_1RE0RE_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_17 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD1RA_0RC0LD_0LD1LF_0LG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1RD1LA_0LC0RD_0RD1RF_0RG1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_18 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_1LE0LF_0RA---_1LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_1RE0RF_0LA---_1RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_19 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA0RF_0LE1RA_1LB1LE_1RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA0LF_0RE1LA_1RB1RE_1LG1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_20 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE1RA_0LB---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE1LA_0RB---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_21 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1RA_1RC0LG_1LB0RF_---1RE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1LA_1LC0RG_1RB0LF_---1LE_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_22 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LD0LB_1RD0RE_1RG1RA_1LB1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1RD0RB_1LD0LE_1LG1LA_1RB1RB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4752_23 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA1RA_1LE1LG_0RB0LE_---1LB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA1LA_1RE1RG_0LB0RE_---1RB_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4752_24 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0LE_1RG0LC_1LF0RA_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0RE_1LG0RC_1RF0LA_1RA0RF_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
