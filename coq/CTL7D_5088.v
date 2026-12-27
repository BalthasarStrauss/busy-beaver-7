(* CTL7D_5088.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5088) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_00 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RD0LC_1LE1RA_---1LF_0LG0LE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LD0RC_1RE1LA_---1RF_0RG0RE_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RD0LC_1RE1RG_1LF1RD_1RG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LD0RC_1LE1LG_1RF1LD_1LG0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LD_1LA1LG_1RA0LF_1LE1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD1RD_1RA1RG_1LA0RF_1RE1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1LE0LA_1LA1LG_1RD0LG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_1RE0RA_1RA1RG_1LD0RG_1LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0LE0LE_0RF1LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0RE0RE_0LF1RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1LD_1RA1LE_---0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD1RD_1LA1RE_---0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_---0LD_1RE0LG_1LF0RD_1LC1RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---0RD_1LE0RG_1RF0LD_1RC1LA_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_---0LD_1RE1LF_1LE0LF_0LG1LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---0RD_1LE1RF_1RE0RF_0RG1RB_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_1LE0LC_1LF---_1RA0LB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LD1RD_1RE0RC_1RF---_1LA0RB_1RE0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_0RE0LC_0LB0LE_1RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LF0RD_0LE0RC_0RB0RE_1LA0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5088_10 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LB_1LE0LD_1LF1RC_0RA---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RB_1RE0RD_1RF1LC_0LA---_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_11 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LE1LD_0LB0LC_1LF0RA_1RG1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_0RE1RD_0RB0RC_1RF0LA_1LG1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_12 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD1LC_1RA1LF_0RG1LF_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD1RC_1LA1RF_0LG1RF_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5088_13 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LE1LD_0LB1RE_1RF0RG_1RA---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RE1RD_0RB1LE_1LF0LG_1LA---_1RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_14 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD1LC_1RE1LE_0LA0RC_0RG1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD1RC_1LE1RE_0RA0LC_0LG1RE_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_15 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE0LC_0RD0LG_0RA0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RA0RD_1RE0RC_0LD0RG_0LA0LE_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_16 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_17 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE0LD_0RB0LA_1LA---_1LG1RD_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RE0RD_0LB0RA_1RA---_1RG1LD_0RD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_18 : ~halts (TM_from_str "1RB1RA_1RC---_0RD0RE_1LE0LB_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_0LD0LE_1RE0RB_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_19 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RE_0LG1LC_1RA0LF_0RB0LD_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LE_0RG1RC_1LA0RF_0LB0RD_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_20 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0RB_1RE---_1LF1LC_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD0LB_1LE---_1RF1RC_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_21 : ~halts (TM_from_str "1RB1RA_1RC0LC_0LD1RF_1LE1LB_0RA1LD_0RE0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RC_0RD1LF_1RE1RB_0LA1RD_0LE0LG_---0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_22 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LE_1RA0LC_0LF0RA_1LG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RE_1LA0RC_0RF0LA_1RG0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_23 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LE_1RA0LC_0LF0RA_1LG0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RE_1LA0RC_0RF0LA_1RG0RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5088_24 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0RE_0RF1LE_---1LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0LE_0LF1RE_---1RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
