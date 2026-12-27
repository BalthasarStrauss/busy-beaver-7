(* CTL7D_4304.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4304) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LG_1RF---_0LB0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RG_1LF---_0RB0RF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LG1LD_1LA0LC_0RE0RF_1LC1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RG1RD_1RA0RC_0LE0LF_1RC1LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LA0LG_0LF1RF_0RC1RB_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RA0RG_0RF1LF_0LC1LB_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4304_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE0LA_0RF1RB_1LA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1LE0RA_0LF1LB_1RA0RG_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_04 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0LG_---1LE_1RA1LF_0RC0LC_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0RG_---1RE_1LA1RF_0LC0RC_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_05 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0LF_---1LE_1RA0LF_1LE1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0RF_---1RE_1LA0RF_1RE1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4304_06 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RD1LC_0LF1RE_0LB1LE_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_1LD1RC_0RF1LE_0RB1RE_1LG1LF_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_07 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_08 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0LC_1RA0LD_1RC0RD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_1RE0RC_1LA0RD_1LC0LD_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_09 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LG_0LE0RF_1LF1RC_1RA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RG_0RE0LF_1RF1LC_1LA0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_10 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LG_0LE0RF_1LF1RC_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RG_0RE0LF_1RF1LC_1LA0RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4304_11 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD1RF_1LB0LD_1RA1LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD1LF_1RB0RD_1LA1RD_1LA0LG_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LC_0RA1LB_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RC_0LA1RB_1LG0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4304_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE1RG_1RA1LF_0RC0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0RC_1LE1LG_1LA1RF_0LC0RD_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LB0LD_1LE1LD_1RA0RC_0LE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RB0RD_1RE1RD_1LA0LC_0RE1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_15 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD1LD_0LB0RE_1RA0LB_1RD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LD1RD_0RB0LE_1LA0RB_1LD1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_16 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA0LF_0RF---_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA0RF_0LF---_1LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LA1LG_1RA---_1RC0LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LB0RD_1RA1RG_1LA---_1LC0RE_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_18 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LE_1LE0LC_1RA0LC_1RG0RE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RE_1RE0RC_1LA0RC_1LG0LE_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_19 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RA_0LE0RG_0LA0RF_1LD1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LA_0RE0LG_0RA0LF_1RD1RE_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_20 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RA_0LE0RG_0LA1RE_1LD1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LA_0RE0LG_0RA1LE_1RD1RE_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_21 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RA_1LE0LD_1LB0LG_0RE---_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LA_1RE0RD_1RB0RG_0LE---_0LD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_22 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_0LE1RD_1RA1LC_0RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_0RE1LD_1LA1RC_0LE1LG_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4304_23 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0RA_1RA1LE_0LF1LB_1LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0LA_1LA1RE_0RF1RB_1RB0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4304_24 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0LC_1LG1LE_0LC1RA_---1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0RC_1RG1RE_0RC1LA_---1LG_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
