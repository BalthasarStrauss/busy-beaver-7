(* CTL7D_5042.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5042) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_00 : ~halts (TM_from_str "1RB1LD_0LC---_1LA0RD_1RE0LF_1RC0RG_1RD0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RA0LD_1LE0RF_1LC0LG_1LD0RD_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5042_01 : ~halts (TM_from_str "1RB1LD_0LC0LB_1RE0LD_1LB0RE_1RF---_0RG1RE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RB_1LE0RD_1RB0LE_1LF---_0LG1LE_0LA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_02 : ~halts (TM_from_str "1RB1LD_0LC0LE_---1LD_1LA0LA_0RC1RF_0RF1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RE_---1RD_1RA0RA_0LC1LF_0LF1LG_1RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_03 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RA1LC_---0LE_1RF0LF_0RB1LD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RG_1LA1RC_---0RE_1LF0RF_0LB1RD_0LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_04 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_1LE1LF_0LB0LE_0LG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_1RE1RF_0RB0RE_0RG0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_05 : ~halts (TM_from_str "1RB1LD_0LC1LA_1LE0LD_1RC1LF_---1LA_0RG0LB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RA_1RE0RD_1LC1RF_---1RA_0LG0RB_0LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_06 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RE_1RF0LG_---1RD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LE_1LF0RG_---1LD_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_07 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RC1LA_1LG0RE_1RF1LE_---1RD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_1LC1RA_1RG0LE_1LF1RE_---1LD_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_08 : ~halts (TM_from_str "1RB1LD_0LC1LC_1RF1RD_1RE0LA_1RC0LB_1LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RC_1LF1LD_1LE0RA_1LC0RB_1RA1LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_09 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RA1LC_0LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LB_1LA1RC_0RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_10 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RD0LD_1LA1RF_1RA0RG_0RC0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LD0RD_1RA1LF_1LA0LG_0LC0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_11 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RD0LD_1LA1RF_1RA1RG_0RC0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LD0RD_1RA1LF_1LA1LG_0LC0RC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_12 : ~halts (TM_from_str "1RB1LD_0LC1RG_0LD1LC_1RE1LF_1RE0RA_---0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_0RD1RC_1LE1RF_1LE0LA_---0RA_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_13 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0RA_1RC0LE_0LF1LE_0LG1RF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0RD0LA_1LC0RE_0RF1RE_0RG1LF_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_14 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD0LA_1LE0RB_0LF0LD_0RC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD0RA_1RE0LB_0RF0RD_0LC0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_15 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RF1RA_---0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LF1LA_---0LG_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_16 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0RA_1LA---_1LF1RB_1LG0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0LA_1RA---_1RF1LB_1RG0RB_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_17 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0RA_1LA---_1LF1RB_1LG1LC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0LA_1RA---_1RF1LB_1RG1RC_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_18 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0RA_1LE0LA_1RF0LD_1RC0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0LA_1RE0RA_1LF0RD_1LC0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_19 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_0RC0RF_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_0LC0LF_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_20 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RF1RB_1LG1LE_1RF1LA_1RA0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RD_1LF1LB_1RG1RE_1LF1RA_1LA0LC_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5042_21 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RE0RA_0LB0LD_1RB1RF_1RE---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_0LE0LA_0RB0RD_1LB1LF_1LE---_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5042_22 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LC_1RE0LG_0RF0RF_1LG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RC_1LE0RG_0LF0LF_1RG---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5042_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
