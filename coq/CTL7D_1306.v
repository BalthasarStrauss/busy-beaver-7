(* CTL7D_1306.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1306) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_00 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD0LC_---1RE_1LF1LE_1RA0LF_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD0RC_---1LE_1RF1RE_1LA0RF_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_01 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD0RA_---1LE_0LF0LE_1LB0LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD0LA_---1RE_0RF0RE_1RB0RA_0RC0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_02 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RA_1LE0LD_1LF1LC_0LA---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD1LA_1RE0RD_1RF1RC_0RA---_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_03 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RD_0LA1RE_---1RF_1LG0RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD1LD_0RA1LE_---1LF_1RG0LA_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_04 : ~halts (TM_from_str "1RB1LG_1RC1RG_1RD0RC_0LE0LA_1LF0LE_1RB---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1LD0LC_0RE0RA_1RF0RE_1LB---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1306_05 : ~halts (TM_from_str "1RB1RA_0LC0LB_0RE1LD_1LB1RF_0RA---_0RE0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_0LE1RD_1RB1LF_0LA---_0LE0LG_1LD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1306_06 : ~halts (TM_from_str "1RB1RA_0LC0LB_0RE1LD_1LB1RF_0RA---_0RE0RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_0LE1RD_1RB1LF_0LA---_0LE0LG_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1306_07 : ~halts (TM_from_str "1RB1RA_0LC0LB_1RE1LD_1LB1RF_1LF---_1RE0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_1LE1RD_1RB1LF_1RF---_1LE0LG_1LD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_08 : ~halts (TM_from_str "1RB1RA_0LC0LD_0LA0LD_1LE1LB_1RF---_0RG1RE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RD_0RA0RD_1RE1RB_1LF---_0LG1LE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_09 : ~halts (TM_from_str "1RB1RA_0LC0LD_0LF0RD_0LE0RF_1LB0LA_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RD_0RF0LD_0RE0LF_1RB0RA_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_10 : ~halts (TM_from_str "1RB1RA_0LC0LD_1LD1LC_0LE0RC_1RE0RF_0RG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RD_1RD1RC_0RE0LC_1LE0LF_0LG0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_11 : ~halts (TM_from_str "1RB1RA_0LC0LD_1LD1LC_0LE0RC_1RE0RF_1RG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RD_1RD1RC_0RE0LC_1LE0LF_1LG0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_12 : ~halts (TM_from_str "1RB1RA_0LC0LE_1RD1LC_1LB0RB_0RF1LE_0RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RE_1LD1RC_1RB0LB_0LF1RE_0LG1RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_13 : ~halts (TM_from_str "1RB1RA_0LC0LF_0LD1LB_1RE1RD_0RA---_0LG0RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_0RD1RB_1LE1LD_0LA---_0RG0LD_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1306_14 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD1LC_0RF1RE_1LB0RG_1LE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD1RC_0LF1LE_1RB0LG_1RE1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_15 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RF1RD_1RE0RA_0RC---_1LG1LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LF1LD_1LE0LA_0LC---_1RG1RF_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_16 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RE1LD_0LC1LC_1RF0RC_---1LA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RG_1LE1RD_0RC1RC_1LF0LC_---1RA_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_17 : ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_0RA0LE_1LF1LF_0LD1RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_---1RD_0LA0RE_1RF1RF_0RD1LG_1RB0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_18 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LE1LD_1LB1LF_1RD0LD_1LG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RE1RD_1RB1RF_1LD0RD_1RG1RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_19 : ~halts (TM_from_str "1RB1RA_0LC0RA_0RA0LD_1LE1RE_1LC1LF_---1LG_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0LA0RD_1RE1LE_1RC1RF_---1RG_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_20 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LA1LD_1LE0LF_1RC0RC_0LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RA1RD_1RE0RF_1LC0LC_0RG0RC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_21 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RA0LD_1LE1RE_1LC1LF_---1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LA0RD_1RE1LE_1RC1RF_---1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1306_22 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RA0LD_1LE1RE_1LC1LF_---1RG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LA0RD_1RE1LE_1RC1RF_---1LG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1306_23 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RF1LD_1LE0LA_0LF0LG_1RG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LF1RD_1RE0RA_0RF0RG_1LG---_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1306_24 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RF1LD_1LE1RB_0LF0LG_1RG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LF1RD_1RE1LB_0RF0RG_1LG---_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
