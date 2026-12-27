(* CTL7D_5460.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5460) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_00 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD0RE_0LF0LE_1RA0RC_1LB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RD0LE_0RF0RE_1LA0LC_1RB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_01 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LD0LD_0RE0LC_---0RF_0RG0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1RD0RD_0LE0RC_---0LF_0LG0RB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5460_02 : ~halts (TM_from_str "1RB1RC_1LA1LF_---1RD_1LE0RG_0RF0LE_1LD0RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_---1LD_1RE0LG_0LF0RE_1RD0LC_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_03 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LF0RD_1RE1RD_1LB1RA_0RE0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1RF0LD_1LE1LD_1RB1LA_0LE0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5460_04 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LG1LD_1RE0RD_1LB0RD_0RC---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0RG1RD_1LE0LD_1RB0LD_0LC---_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_05 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD1RA_1LE0LD_0RB0LF_1LG1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_1RD1LA_1RE0RD_0LB0RF_1RG1RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_06 : ~halts (TM_from_str "1RB1RD_0RC---_0LD0LE_1LE0RD_1RA0LF_1RG1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0RD0RE_1RE0LD_1LA0RF_1LG1RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_07 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LE_---1RA_1LG0RF_0LA1RE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_0LA1RE_---1LA_1RG0LF_0RA1LE_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_---0RA_1RE1RC_1LF1LF_1RC1RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_---0LA_1LE1LC_1RF1RF_1LC1LG_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_---0LD_1RE1LF_1RA1RA_0LB0LE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_---0RD_1LE1RF_1LA1LA_0RB0RE_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE0RD_1LC1LG_1LG1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE0LD_1RC1RG_1RG1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_11 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_0LF0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_0RF0RG_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5460_12 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RA0LB_1RE1LB_---0RF_1LB1RC_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LA0RB_1LE1RB_---0LF_1RB1LC_0RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_13 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RF_1LE0LA_1RD0LF_0RB0LG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LF_1RE0RA_1LD0RF_0LB0RG_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_14 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RG_0LE0LD_1LF0RA_0RA1LD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LG_0RE0RD_1RF0LA_0LA1RD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_15 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LG_1RF0RA_1LC0RE_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE0RG_1LF0LA_1RC0LE_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_16 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_1LC0RE_1LD0RD_1LG1LC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RF1LD_1RC0LE_1RD0LD_1RG1RC_0RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_17 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RG0RD_1LE---_0LF0RG_0LB0LA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0LG0LD_1RE---_0RF0LG_0RB0RA_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_18 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RD1LA_1RA1RF_0LC1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LD1RA_1LA1LF_0RC1RE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_19 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD0RB_0RE0LF_1RG0RF_1LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RD0LB_0LE0RF_1LG0LF_1RC0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_20 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LD1LC_0RE0LB_1RF0RA_1LC0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_1RD1RC_0LE0RB_1LF0LA_1RC0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD---_1LA0LF_1RB1LD_0RE1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD---_1RA0RF_1LB1RD_0LE1RE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_22 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD0RE_1LD1RA_0RB0RF_1LF0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_0RD0LE_1RD1LA_0LB0LF_1RF0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_23 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LB_---1RF_1LG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RB_---1LF_1RG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5460_24 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LF_0RE0LF_---1RA_1LD0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RF_0LE0RF_---1LA_1RD0LG_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
