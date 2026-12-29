(* CTL7D_6855.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6855) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6855_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD0LF_1LE1LB_1LD1LC_1RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0LD0RF_1RE1RB_1RD1RC_1LA0RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_01 : ~halts (TM_from_str "1RB1RC_1LA0LA_1RB1RD_1LD0RE_---0RF_0RG0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1LB1LD_1RD0LE_---0LF_0LG0RG_1RG1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_02 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RF1RD_1LB0RG_0LB0RC_0RA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LF1LD_1RB0LG_0RB0LC_0LA1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6855_03 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RD_1LE0RC_1LF1LG_1RA0LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LD_1RE0LC_1RF1RG_1LA0RG_0LC0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_04 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RF0RD_1LC1LE_1RD1LB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LF0LD_1RC1RE_1LD1RB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_0RA0LD_0LE1LC_1RA0LE_0RG---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_0LA0RD_0RE1RC_1LA0RE_0LG---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_06 : ~halts (TM_from_str "1RB1RC_1RC0LB_0RD0RA_0LE1RF_1LD1LB_0RG0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0LD0LA_0RE1LF_1RD1RB_0LG0LE_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_07 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD0LC_0RE0LB_1RC0RF_1RG---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_1RD0RC_0LE0RB_1LC0LF_1LG---_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_08 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1LA_1RE0RG_1LF1RD_0LG0LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD1RA_1LE0LG_1RF1LD_0RG0RF_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6855_09 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RC1LA_0RG1RE_0RF0LB_1LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LC1RA_0LG1LE_0LF0RB_1RG---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6855_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RF1RE_0RC1RG_0RA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LF1LE_0LC1LG_0LA0RE_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_11 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RF1RA_1LE0RB_1LE1LA_0RG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LF1LA_1RE0LB_1RE1RA_0LG---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_12 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RA1LC_---1RE_1RF0LB_0RG0RF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LA1RC_---1LE_1LF0RB_0LG0LF_1RB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_13 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD1LD_0RB0RG_1RF1LD_1RA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LD1RD_0LB0LG_1LF1RD_1LA---_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RF1LD_1RE0LE_0LG1LF_---1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LF1RD_1LE0RE_0RG1RF_---1LA_1RC1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RG1LD_1RE0LE_0LG1LF_---1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LG1RD_1LE0RE_0RG1RF_---1LA_1RC1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RB1RF_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LB1LF_0LG1LD_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_1LC1RF_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_1RC1LF_0LG1LD_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_18 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD1RC_0RB1LE_1RA0LD_1LF1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD1LC_0LB1RE_1LA0RD_1RF1LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LE0RD_0RB0LC_1LF1RE_1RA0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RE0LD_0LB0RC_1RF1LE_1LA0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6855_20 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF0RA_1LE0LA_---0LB_1LA0LD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RF0LA_1RE0RA_---0RB_1RA0RD_0LG1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_21 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0LG0RE_---0RF_0RC0LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0RG0LE_---0LF_0LC0RC_1LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_22 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0LG0RE_---0RF_0RC0LD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0RG0LE_---0LF_0LC0RD_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_23 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LD_1RB1RE_---0RF_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RD_1LB1LE_---0LF_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6855_24 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_---0RE_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_---0LE_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
