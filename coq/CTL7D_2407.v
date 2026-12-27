(* CTL7D_2407.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2407) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_00 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_0LE0LB_1RA0LF_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_0RE0RB_1LA0RF_0LA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2407_01 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_0LE0LB_1RA1LF_0RC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_0RE0RB_1LA1RF_0LC1RG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0LC0RA_1LF---_1RD0LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1RE_0RC0LA_1RF---_1LD0RF_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LF_0LE0LC_0RF0LD_1RA1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RF_0RE0RC_0LF0RD_1LA1LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2407_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LA0LD_1RA0LC_1RF1RE_1LD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RA0RD_1LA0RC_1LF1LE_1RD0LG_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE0LE_1LF1LE_0RG0LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_---0RD_0RE0RE_1RF1RE_0LG0RC_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_07 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LA_1LE1LD_0RB---_1RA1LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1RA_1RE1RD_0LB---_1LA1RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2407_08 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LA_1LE0LD_0LF0LD_0RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD1RA_1RE0RD_0RF0RD_0LG1RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2407_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LE_1RE0RA_1LF0LC_1LC0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD0RE_1LE0LA_1RF0RC_1RC0RF_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_10 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RE0LD_0RC1LB_1RA1RF_0RG---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_1LE0RD_0LC1RB_1LA1LF_0LG---_1RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_11 : ~halts (TM_from_str "1RB0RB_0LC0LE_1LD1LC_1RA1RF_1RD1LF_0LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1RD1RC_1LA1LF_1LD1RF_0RG0LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_12 : ~halts (TM_from_str "1RB0RB_0LC0RC_0LD1LC_1RE0LE_1RF0LG_1LC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_0RD1RC_1LE0RE_1LF0RG_1RC1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_13 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD---_1RE0RG_0LB0LE_1LE1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD---_1LE0LG_0RB0RE_1RE1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0RD_1RE0RC_0LB0LG_1LE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0LD_1LE0LC_0RB0RG_1RE1RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_15 : ~halts (TM_from_str "1RB0RB_1LB1LC_0LD0LG_0RE0LA_1LD1RF_1RC0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_0RD0RG_0LE0RA_1RD1LF_1LC0LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_16 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC0LD_1RE0LF_0RA0RG_1RD1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC0RD_1LE0RF_0LA0LG_1LD1LC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_17 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG0LD_0LE1LC_1LF1LD_1LC---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG0RD_0RE1RC_1RF1RD_1RC---_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_18 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LA1RB_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RA1LB_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_19 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA0LD_1RE0LF_0RE1RF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA0RD_1LE0RF_0LE1LF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_20 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RD1RC_0LB0RC_1LA0LF_0LG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1LD1LC_0RB0LC_1RA0RF_0RG0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_21 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB0LE_---1RF_1LF0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB0RE_---1LF_1RF0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_22 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB1LF_---1LG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB1RF_---1RG_0LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LC_0RG0RF_1LA1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RC_0LG0LF_1RA1LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2407_24 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1RD_---1LB_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1LD_---1RB_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
