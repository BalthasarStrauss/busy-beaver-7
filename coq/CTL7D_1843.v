(* CTL7D_1843.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1843) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_00 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RD0LD_1RE1LF_1RA---_0LF0RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LD0RD_1LE1RF_1LA---_0RF0LC_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_01 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RD0LD_1RE1RA_1RA---_0LF0RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LD0RD_1LE1LA_1LA---_0RF0LC_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_02 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF0LD_1LE---_1LB1LC_0RE0RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF0RD_1RE---_1RB1RC_0LE0LA_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0LE0LA_1RE1LD_0RG0RB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_0RE0RA_1LE1RD_0LG0LB_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0LE0RE_1RA1LG_1LD0LB_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_0RE0LE_1LA1RG_1RD0RB_0LG1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1843_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0LE1LF_1LA1RA_1LG0LB_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_0RE1RF_1RA1LA_1RG0RB_0RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0RE0LF_1LA1LG_1RE1LC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_0LE0RF_1RA1RG_1LE1RC_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE0LE_1RB0LD_0RG0LG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE0RE_1LB0RD_0LG0RG_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE0LE_1RB0LD_0RG1RB_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE0RE_1LB0RD_0LG1LB_0LB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1RC1LE_1RB1LG_1LA0LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1LC1RE_1LB1RG_1RA0RD_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_0RE0LB_1RA---_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RB_0LE0RB_1LA---_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_0RE0LA_1RE0RB_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_0LE0RA_1LE0LB_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_0RE0LA_1RE1LB_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_0LE0RA_1LE1RB_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0RC1RB_1LF---_1RA1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0LC1LB_1RF---_1LA1RG_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0RC1RB_1LF---_1RA1LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0LC1LB_1RF---_1LA1RG_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LG0LD_1LE0LE_1LA0LB_0LB1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RG0RD_1RE0RE_1RA0RB_0RB1RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LG0RD_1LA1LE_0LD---_0RB0LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RG0LD_1RA1RE_0RD---_0LB0RF_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LG0RD_1LA1LE_0LD---_0RB0LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RG0LD_1RA1RE_0RD---_0LB0RF_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1843_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LG1LD_0LE---_1RF0LD_1LF1LB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RG1RD_0RE---_1LF0RD_1RF1RB_1RA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_0LE---_0LB1LD_0RG0LC_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_0RE---_0RB1RD_0LG0RC_1RE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RC0LD_1LE---_1LF1LB_1RG0LE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LC0RD_1RE---_1RF1RB_1LG0RE_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE1LD_0LC0LD_1RE0LB_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE1RD_0RC0RD_1LE0RB_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1843_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RG0LD_0LE---_0LF1LD_0RB0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LG0RD_0RE---_0RF1RD_0LB0RC_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1843_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA0RD_0LE1LD_1LF---_1LG0LB_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA0LD_0RE1RD_1RF---_1RG0RB_1RC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
