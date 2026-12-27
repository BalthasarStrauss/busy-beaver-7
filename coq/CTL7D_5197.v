(* CTL7D_5197.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5197) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_00 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LB_0RE1LA_1RB0RC_0LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RB_0LE1RA_1LB0LC_0RB1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_01 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA0LB_1RF0RE_0RA---_0LF0LG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA0RB_1LF0LE_0LA---_0RF0RG_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_02 : ~halts (TM_from_str "1RB0LD_1LC1RD_1RC0LB_1RE0RG_0LE1LF_0RC1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1LC0RB_1LE0LG_0RE1RF_0LC1RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RB_1LF0LE_0LG0RD_1LB---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD0LB_1RF0RE_0RG0LD_1RB---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_04 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD0RG_1RE0LA_0LF1RD_0RA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD0LG_1LE0RA_0RF1LD_0LA1RB_0LE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5197_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RC_1LF0RE_1RD1RC_0LA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LC_1RF0LE_1LD1LC_0RA0RB_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5197_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RC_1LF0RE_1RD1RC_0LA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LC_1RF0LE_1LD1LC_0RA0RB_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5197_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0RG1LE_1LF0RD_0LC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LE_0LG1RE_1RF0LD_0RC1LA_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_0RE1RE_0LA1LF_0LD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_0LE1LE_0RA1RF_0RD0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_1LC1LE_0LA1LG_1RA0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_1RC1RE_0RA1RG_1LA0LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RE_1RB1LC_1RA1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LE_1LB1RC_1LA1RE_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB0LF_1LA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB0RF_1RA1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LE_1LA1LC_0RB0LF_1RA1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD0RE_1RA1RC_0LB0RF_1LA1RA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_1RA1LA_1RF0LE_1RC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LG_1LA1RA_1LF0RE_1LC0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1LE_1LE1RG_0LA1LA_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD1RE_1RE1LG_0RA1RA_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_15 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LA0LD_0RF1RE_0LC0RC_1RG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RA0RD_0LF1LE_0RC0LC_1LG---_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_16 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LA_1RA0LF_1LB0LC_1LG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_0LD1RA_1LA0RF_1RB0RC_1RG0RF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_17 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RB1LE_1RF1LB_0RG0LC_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_---1RA_1LB1RE_1LF1RB_0LG0RC_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5197_18 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LE1RD_0RA0RC_1LF0LG_0LA0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RE1LD_0LA0LC_1RF0RG_0RA0LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_0RA0LA_0LC---_0LF0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LF1RD_0LA0RA_0RC---_0RF0LG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_20 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_0RA0LA_0LC---_1RA0LE_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LF1RD_0LA0RA_0RC---_1LA0RE_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_21 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RG1RE_1LF1LC_---1LC_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LG1LE_1RF1RC_---1RC_0RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_22 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LF1LD_0RE0LC_0RA1LB_0RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RF1RD_0LE0RC_0LA1RB_0LA0RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5197_23 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RF_0RE0LA_1LB0LB_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0LF_0LE0RA_1RB0RB_0LG0LA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5197_24 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1LE0RF_1LA0LD_1RD0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1RE0LF_1RA0RD_1LD0LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
