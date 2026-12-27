(* CTL7D_4003.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4003) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_00 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD0LC_1LE1RA_1LC1LE_0RG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1LD0RC_1RE1LA_1RC1RE_0LG0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_01 : ~halts (TM_from_str "1RB0RF_1LB0RC_1RA1LD_0LC0LE_1LC0LG_0RB0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1LA1RD_0RC0RE_1RC0RG_0LB0RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0RD_1RA1RE_1RC0LG_1LE1LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0LD_1LA1LE_1LC0RG_1RE1RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LG1LD_1LE1RD_0RA0LE_1RG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RG1RD_1RE1LD_0LA0RE_1LG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_04 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_1RE1LD_0RC0LF_1RG1LE_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_1LE1RD_0LC0RF_1LG1RE_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4003_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE1RD_1LB0LD_1LD0LF_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LE1LD_1RB0RD_1RD0RF_0LC0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG1LD_1LE---_1LF0LB_1RB1RG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG1RD_1RE---_1RF0RB_1LB1LG_1RF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1LG_1LF1RF_0LC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE1RG_1RF1LF_0RC0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_08 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE1LD_0LC0LG_0RF1LC_1LB1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE1RD_0RC0RG_0LF1RC_1RB1LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD0LD_1LE1LB_1LF0LC_1RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD0RD_1RE1RB_1RF0RC_1LG1LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1LF1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1RF1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_11 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LB_1RA0LA_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RB_1LA0RA_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1LB_0RE0LC_1LC1RA_1RA1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1RB_0LE0RC_1RC1LA_1LA1LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE1LD_0RD0LC_1RA0RG_1LF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE1RD_0LD0RC_1LA0LG_1RF0LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE1LF_0LB0LE_1RB1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE1RF_0RB0RE_1LB1LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4003_15 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA1LD_1LE0RG_1LF0LE_1RD0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_0LA1RD_1RE0LG_1RF0RE_1LD0LC_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_16 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_17 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LC_1RB0LB_0RD---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1RD_0LE0RC_1LB0RB_0LD---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_18 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1RD_---0LE_0LF1LE_1RC0LF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1LD_---0RE_0RF1RE_1LC0RF_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_19 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RE_1RF0LC_0LD1RC_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LE_1LF0RC_0RD1LC_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_20 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_0LD0LE_0RF0LB_1RA---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_0RD0RE_0LF0RB_1LA---_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_21 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD1RE_1LA0LC_1LA0RG_---1LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD1LE_1RA0RC_1RA0LG_---1RC_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_22 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD---_0LE1LD_0RF1LF_1RA0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD---_0RE1RD_0LF1RF_1LA0RG_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_23 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD---_1RE0RD_1LF0LB_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD---_1LE0LD_1RF0RB_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4003_24 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_1LE0LD_0LF1LE_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_1RE0RD_0RF1RE_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
