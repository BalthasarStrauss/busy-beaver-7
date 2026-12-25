(* CTL7D_097.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 97) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_00 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RA0LD_0LE1RG_1LF0LF_1RC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LA0RD_0RE1LG_1RF0RF_1LC0RC_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_01 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RG1LD_1RE0LB_1RF0LE_0RG---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0LG1RD_1LE0RB_1LF0RE_0LG---_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE0RA_1LC0LB_1LA0LB_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE0LA_1RC0RB_1RA0RB_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LC_1LE1LA_0RF0LE_1RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LD0RC_1RE1RA_0LF0RE_1LA1LC_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_04 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0LD_1RE1RG_1LF0LF_1LC1LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD0RD_1LE1LG_1RF0RF_1RC1RE_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_05 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_1RE1RA_1LF0LF_0RB0LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD1LA_1LE1LA_1RF0RF_0LB0RG_0RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_06 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LD0RG_---1LE_1LF1LE_0RG1RB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_0RD0LG_---1RE_1RF1RE_0LG1LB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_07 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0RG_1LF1LE_---0LD_0LA0LB_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0LG_1RF1RE_---0RD_0RA0RB_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_08 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD1RE_1LA0LD_0LF0RA_0RG0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1RD1LE_1RA0RD_0RF0LA_0LG0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD0RF_1LE1LB_0LA0LG_1LE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0RD0LF_1RE1RB_0RA0RG_1RE1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_10 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1RF_1LA0LD_0RG0LF_0LE0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD1LF_1RA0RD_0LG0RF_0RE0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_11 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_1LB1LC_1LB1LF_0LB0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD0LA_1RB1RC_1RB1RF_0RB0RG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_12 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_0LE1LD_1RG1LF_0LG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD1LA_0RE1RD_1LG1RF_0RG0RB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0RC_0RG1RE_1LB---_1RB0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0LC_0LG1LE_1RB---_1LB0RB_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA0LA_0RG0LE_1LF---_0LC1LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA0RA_0LG0RE_1RF---_0RC1RB_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_15 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA0LE_1LC1RF_1LA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA0RE_1RC1LF_1RA1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_16 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA0LE_1LC1RF_1RF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA0RE_1RC1LF_1LF1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_17 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA1LE_0RB0RD_1LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA1RE_0LB0LD_1RC1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_18 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA1LE_1RD0RB_1LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA1RE_1LD0LB_1RC1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_19 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RE_1LC1RF_0LF1RE_1LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RA0LE_1RC1LF_0RF1LE_1RG1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_097_20 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LA1RG_0LE0RG_0LF1LE_1LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_0RA1LG_0RE0LG_0RF1RE_1RB0RE_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_21 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0LE_0LF0LC_1LC0RA_0RB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0RE_0RF0RC_1RC0LA_0LB---_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_22 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RE_1LC1LE_1RF1RA_1RG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_0RD0LE_1RC1RE_1LF1LA_1LG0RB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_23 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0RA_1LB0LC_---0LF_0LG1LB_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0LA_1RB0RC_---0RF_0RG1RB_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_24 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0RA_1LB0LC_1RG0LF_0LE1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0LA_1RB0RC_1LG0RF_0RE1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
