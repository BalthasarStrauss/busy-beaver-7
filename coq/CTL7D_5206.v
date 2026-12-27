(* CTL7D_5206.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5206) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_00 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_0LB0LE_1RA0LF_0LD0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_0RB0RE_1LA0RF_0RD0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LA_0LC1RF_1RD1LB_---0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RA_0RC1LF_1LD1RB_---0LA_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5206_02 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RG_0RF0LA_0LC---_0RB1RC_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LG_0LF0RA_0RC---_0LB1LC_1RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_03 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RG_---0LE_0LA0LF_1RF1LC_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LG_---0RE_0RA0RF_1LF1RC_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5206_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RD1LA_0LE0LG_1RA0LF_1LB0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LD1RA_0RE0RG_1LA0RF_1RB0RD_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5206_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RD1LA_0LE0RB_1RA0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LD1RA_0RE0LB_1LA0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5206_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RA1LA_0LE1LG_0RB0LF_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LA1RA_0RE1RG_0LB0RF_1RB0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_07 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD0RG_1LE0LE_1LA1RA_---0LD_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_1LD0LG_1RE0RE_1RA1LA_---0RD_1LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_08 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD---_1RE0RG_1LB1LA_0LG1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_0LD---_1LE0LG_1RB1RA_0RG1LF_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_09 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD1RE_1LB0LA_1RG0RA_0LB1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_1RD1LE_1RB0RA_1LG0LA_0RB1RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_10 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RG_1RE0LE_1LG1LA_---1LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0LG_1LE0RE_1RG1RA_---1RE_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0LC0RC_0RB0LC_0LA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0RC0LC_0LB0RC_0RA1RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA1LG_1RB1RC_0LE0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA1RG_1LB1LC_0RE0LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LF0LD_1LA1LG_1RB1RC_0LE0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RF0RD_1RA1RG_1LB1LC_0RE0LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_14 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LD_0LE1LG_---1LA_0RG0LC_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RD_0RE1RG_---1RA_0LG0RC_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_15 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0LC_1RE1LC_1RF0RA_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0RC_1LE1RC_1LF0LA_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_16 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LD_1RA1LE_1LD0LC_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RD_1LA1RE_1RD0RC_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_17 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_1RE0RC_1LC1RB_0LB1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RA_1LE0LC_1RC1LB_0RB1RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_18 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0LA_1RE0RF_1LF1LA_0RC0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0RA_1LE0LF_1RF1RA_0LC0RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_19 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LA_1RG1RE_---0LC_1LC1LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RA_1LG1LE_---0RC_1RC1RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_20 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0LG_0RA0RB_1LA0RB_0LA---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0RG_0LA0LB_1RA0LB_0RA---_1RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_21 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0LD_1LE1LA_1RG1RC_---1LD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0RD_1RE1RA_1LG1LC_---1RD_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_22 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_0RE0LD_1RF0LA_1RA0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_0LE0RD_1LF0RA_1LA0LC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_23 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LB_1RA0LA_1LB1RF_0RB1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0RB_1LA0RA_1RB1LF_0LB1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5206_24 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LA_1LF1RE_0RF0RD_0LA0RC_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_---1RA_1RF1LE_0LF0LD_0RA0LC_0RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
