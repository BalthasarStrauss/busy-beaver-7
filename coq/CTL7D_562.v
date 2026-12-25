(* CTL7D_562.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 562) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_00 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD1RD_1LE0LE_1LA1LD_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_0RD1LD_1RE0RE_1RA1RD_1LG0LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_01 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_1LE1LE_0LA0LD_0RG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LA_1RE1RE_0RA0RD_0LG1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_02 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_1LE1LE_0LA0LD_0RG1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LA_1RE1RE_0RA0RD_0LG1LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_03 : ~halts (TM_from_str "1RB0RC_0RC1RF_1RD1LC_1LE0LE_1RB0LD_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1LD1RC_1RE0RE_1LB0RD_1LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_04 : ~halts (TM_from_str "1RB0RC_0RC1RF_1RD1RB_1LE1RE_1RA0LF_0LE0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1LD1LB_1RE1LE_1LA0RF_0RE0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_05 : ~halts (TM_from_str "1RB0RC_1LA---_---1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_---1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_06 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_1RF0RG_1LC1LE_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_1LF0LG_1RC1RE_0RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_07 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_08 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_09 : ~halts (TM_from_str "1RB0RC_1LA---_0RD1LD_0LE1LD_1RF0LF_1RG1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LD1RD_0RE1RD_1LF0RF_1LG1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_10 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LD_1RE0LC_0RF0RG_1LC1RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RD0RD_1LE0RC_0LF0LG_1RC1LA_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_11 : ~halts (TM_from_str "1RB0RC_1LA---_1LD1LD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RD1RD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_12 : ~halts (TM_from_str "1RB0RC_1LA---_1LD1RC_0LG1LE_1LF0RG_0LA0RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RD1LC_0RG1RE_1RF0LG_0RA0LA_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_13 : ~halts (TM_from_str "1RB0RC_1LA---_1RC1LD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LC1RD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_14 : ~halts (TM_from_str "1RB0RC_1LA---_1RE0LD_1RE0LG_0RF0RC_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE0RD_1LE0RG_0LF0LC_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_15 : ~halts (TM_from_str "1RB0RC_1LA---_1RF1LD_1LE0LE_1RC0LD_1RA0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LF1RD_1RE0RE_1LC0RD_1LA0LG_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_16 : ~halts (TM_from_str "1RB0RC_1LA0LA_1RD1LC_1RG1LE_---0LF_1RA0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RA_1LD1RC_1LG1RE_---0RF_1LA0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_562_17 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RE1LB_1RG0LC_1RF1RD_0RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_0LE1RB_1LG0RC_1LF1LD_0LA0LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_18 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_---0LC_1LF1RG_0RE1RF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LE1RB_---0RC_1RF1LG_0LE1LF_1RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_19 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RG0RD_1LE0LF_1LB0RA_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LG0LD_1RE0RF_1RB0LA_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_20 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RG1RD_1LB0RA_0RD0LF_1RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LG1LD_1RB0LA_0LD0RF_1LG0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_21 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RE0RD_1RC0RB_1LF---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_0LE0LD_1LC0LB_1RF---_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_562_22 : ~halts (TM_from_str "1RB0RC_1LA0LF_1LD1RC_1LE1RA_0LA1LF_0LE1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1RD1LC_1RE1LA_0RA1RF_0RE1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_562_23 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LD1LC_1RE0LF_1LF1RA_---0LG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RD1RC_1LE0RF_1RF1LA_---0RG_0RB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_562_24 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LF1RD_1LE0LG_0LB1LC_1LA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RF1LD_1RE0RG_0RB1RC_1RA1RE_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
