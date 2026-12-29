(* CTL7D_6774.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6774) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_00 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_---1RE_1LD1RF_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_---1LE_1RD1LF_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_01 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_0LA1RE_1RF0LD_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_0RA1LE_1LF0RD_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_0LD1RE_1RF0RD_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_0RD1LE_1LF0LD_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_0LE1RE_1RF0RD_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_0RE1LE_1LF0LD_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6774_04 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA1RD_1LC0RE_0LC0RD_1LG0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA1LD_1RC0LE_0RC0LD_1RG0LF_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6774_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LE0RC_1LA1LF_0LA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RE0LC_1RA1RF_0RA0RG_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6774_06 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LE0RC_1LA1LF_0RG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RE0LC_1RA1RF_0LG0RB_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6774_07 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LE0RC_1LA1LF_1LG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RE0LC_1RA1RF_1RG0RB_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6774_08 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LE0RC_1LA1LG_0RC0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RE0LC_1RA1RG_0LC0RB_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6774_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0RD_0LF0RC_1LA1LF_0RB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0LD_0RF0LC_1RA1RF_0LB0RG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RC0LB_0RD1RE_1LA0LE_1LG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LC0RB_0LD1LE_1RA0RE_1RG---_0LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RF1LD_1RB---_1LE0RB_1RG1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LF1RD_1LB---_1RE0LB_1LG1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LB1RD_0RE0RD_0LB1LF_1LG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RB1LD_0LE0LD_0RB1RF_1RG0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_14 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LC_1LE1RG_1LB0LA_0LA1RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RC_1RE1LG_1RB0RA_0RA1LG_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_15 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RC_0RE1LA_1LE1LB_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LC_0LE1RA_1RE1RB_1LG1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_16 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA1LG_1LD1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA1RG_1RD1LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_17 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LB0LF_---1LA_0LD0RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LB_1RB0RF_---1RA_0RD0LG_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_18 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_19 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RA_1RE0RG_1LA---_1LB1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1LA_1LE0LG_1RA---_1RB1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1LA_1LE1LD_1RF0LC_1LG1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1RA_1RE1RD_1LF0RC_1RG1LF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6774_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_0LE1LD_1RA0RC_1LG1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_0RE1RD_1LA0LC_1RG1RF_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_22 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0LG_1RE0RC_1RF1LB_1LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0RG_1LE0LC_1LF1RB_1RA0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6774_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RB_1LA1LC_1RD1RC_0LG---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LB_1RA1RC_1LD1LC_0RG---_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6774_24 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RD_0RA0LE_1LC0LC_1RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LD_0LA0RE_1RC0RC_1LF1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
