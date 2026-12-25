(* CTL7D_223.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 223) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_00 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RE1LD_1LB0RG_0RF1LA_---1RD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1LE1RD_1RB0LG_0LF1RA_---1LD_1RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_01 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RE1LD_1LB0RG_0RF1LA_---1RD_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1LE1RD_1RB0LG_0LF1RA_---1LD_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_02 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RE1LD_1LB0RG_1RF1LA_---0LD_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1LE1RD_1RB0LG_1LF1RA_---0RD_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_---1RD_1RE1LD_0RF1RA_0RG0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_---1LD_1LE1RD_0LF1LA_0LG0LB_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LB1LA_1RE0RB_1RA1RF_1RG---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_0RB1RA_1LE0LB_1LA1LF_1LG---_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA1LB_1RE0RF_0RB0LF_1RG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RA1RB_1LE0LF_0LB0RF_1LG1RA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_06 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA1LB_1RE0RF_0RB1LD_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RA1RB_1LE0LF_0LB1RD_1LG0RC_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA1LB_1RE0RF_0RB1LD_1RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RA1RB_1LE0LF_0LB1RD_1LG0RE_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RF0LD_1LA0LB_0RF---_1RG0LB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_0LF0RD_1RA0RB_0LF---_1LG0RB_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RF0LD_1LA0LB_0RF---_1RG0LF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_0LF0RD_1RA0RB_0LF---_1LG0RF_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_10 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1LC_1LA0LB_1RD1RF_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1RC_1RA0RB_1LD1LF_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_11 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RD0LD_1LA0RF_0RC---_0RB0LG_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1LD0RD_1RA0LF_0LC---_0LB0RG_1LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_12 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE0LD_0RC0LG_0RF1LA_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE0RD_0LC0RG_0LF1RA_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_13 : ~halts (TM_from_str "1RB0LA_0LC0RF_---1RD_1LD1LE_1LA0LG_1RA1RF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_---1LD_1RD1RE_1RA0RG_1LA1LF_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_14 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LE0RD_1LC0RF_1LA1LG_1RC1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0RE0LD_1RC0LF_1RA1RG_1LC1RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_223_15 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LC_0RG1RE_1RA1LE_0RD1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LD1RC_0LG1LE_1LA1RE_0LD1RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_223_16 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RG1LD_0RD1RE_1RA1LE_0RC0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LG1RD_0LD1LE_1LA1RE_0LC0LA_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_17 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RG1LD_0RE1LG_1LG1RF_0RE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LG1RD_0LE1RG_1RG1LF_0LE0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_18 : ~halts (TM_from_str "1RB0LA_0LC0RG_---1RD_1LE0LE_0LC1LF_1LA0LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LG_---1LD_1RE0RE_0RC1RF_1RA0RD_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_19 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE0RD_1LC0RG_0RE0LF_1LA---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE0LD_1RC0LG_0LE0RF_1RA---_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_20 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RD1LC_1RG0LE_1LA0RF_0RB---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RB_1LD1RC_1LG0RE_1RA0LF_0LB---_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_21 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RE1LD_1LB0RG_0RF1LA_---1RD_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RB_1LE1RD_1RB0LG_0LF1RA_---1LD_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_22 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RE1LD_1LB0RG_1RF1LA_---0LD_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RB_1LE1RD_1RB0LG_1LF1RA_---0RD_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_223_23 : ~halts (TM_from_str "1RB0LA_0LC1LG_1RD1LC_0LB0RE_1RF1LG_0RC0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RG_1LD1RC_0RB0LE_1LF1RG_0LC0LA_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_223_24 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1LA_0RE0RG_1RF0LA_1LC1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1RA_0LE0LG_1LF0RA_1RC1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
