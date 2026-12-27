(* CTL7D_4334.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4334) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_00 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE1RD_1LA1LD_1LF---_0LC0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE1LD_1RA1RD_1RF---_0RC0RG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_01 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RF0LD_0RE0LC_0LB0LE_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LF0RD_0LE0RC_0RB0RE_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LD1LD_1RE0LC_1RF0RA_0RG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0RD1RD_1LE0RC_1LF0LA_0LG---_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1LE_0LE1LB_1RF1LC_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1RE_0RE1RB_1LF1RC_0LG---_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_04 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RF_1LE0LE_0LA1LD_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LF_1RE0RE_0RA1RD_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE0LA_0LF0LE_1LA1LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD---_1RE0RA_0RF0RE_1RA1RF_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_06 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE1RB_0LF0LE_1LA1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD---_1RE1LB_0RF0RE_1RA1RF_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_07 : ~halts (TM_from_str "1RB1RB_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_08 : ~halts (TM_from_str "1RB1RB_1LC---_1LE1LD_1RE0LA_1RG0LF_0RD1LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC---_1RE1RD_1LE0RA_1LG0RF_0LD1RC_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4334_09 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1RE0LG_1LB1RF_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1LE0RG_1RB1LF_1LE---_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_10 : ~halts (TM_from_str "1RB1RC_0LA1LF_0RD0RC_1RE0LG_0LB1RC_1LB---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RF_0LD0LC_1LE0RG_0RB1LC_1RB---_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_11 : ~halts (TM_from_str "1RB1RC_0LC1LB_0RE1LD_1RB1LE_1RF0LB_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_0LE1RD_1LB1RE_1LF0RB_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_12 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LD1LC_1RE0LA_0RF0RF_1RB0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1RD1RC_1LE0RA_0LF0LF_1LB0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_13 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD0LB_1LE1LG_1LA1LF_1RG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_1RD0RB_1RE1RG_1RA1RF_1LG---_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_14 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0LE_1LA0RF_---1LD_1LG1RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0RE_1RA0LF_---1RD_1RG1LF_1LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_15 : ~halts (TM_from_str "1RB1RC_1LA---_1RD0LC_1RE1RF_1LF1LC_0RG0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LD0RC_1LE1LF_1RF1RC_0LG0RE_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4334_16 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_1RE0RD_1LF1RB_1LC0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LA0RD_1LE0LD_1RF1LB_1RC0RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4334_17 : ~halts (TM_from_str "1RB1RC_1LC---_0RD0LD_0LE1RD_1RA1RF_1LG0RF_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LD0RD_0RE1LD_1LA1LF_1RG0LF_0RG1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_18 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LD1LB_1RE0LB_---0RF_0RG1RF_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1RD1RB_1LE0RB_---0LF_0LG1LF_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1RA_1LE0LD_1LA1LE_1RG1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1LA_1RE0RD_1RA1RE_1LG1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_20 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_1LE1LC_1LF1LA_1RA---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RB_1RE1RC_1RF1RA_1LA---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_21 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RF0LD_1RE1LD_0LB0RC_1RG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1LF0RD_1LE1RD_0RB0LC_1LG1RA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_22 : ~halts (TM_from_str "1RB1RC_1LC1RC_1LE1RD_0RE0RB_---0LF_1RG0LA_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1RE1LD_0LE0LB_---0RF_1LG0RA_0LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_23 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RA1LC_0LF1RF_---0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LA1RC_0RF1LF_---0LG_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4334_24 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD1LC_1LE0LC_1RE0RB_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD1RC_1RE0RC_1LE0LB_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
