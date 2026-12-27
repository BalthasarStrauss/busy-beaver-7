(* CTL7D_3694.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3694) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_00 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LC_1RB1LA_0RF0LA_0RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0RC_1LB1RA_0LF0RA_0LA1LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3694_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RD_1RB0LA_1RF1LB_1RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LD_1LB0RA_1LF1RB_1LC0RG_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LA_1RE0RC_1LF0LB_0LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0RA_1LE0LC_1RF0RB_0RG1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3694_03 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_1RG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_1LG1LC_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1LB1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1RB1RA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3694_05 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD0RE_0LE0LF_1RA0LD_1LG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1RD0LE_0RE0RF_1LA0RD_1RG1RB_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_06 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1LE1LG_1RF1LE_---0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1RE1RG_1LF1RE_---0RD_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0RC_1LE1RA_0RF0LE_1LD1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD0LC_1RE1LA_0LF0RE_1RD1LF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF0LE_1LG1RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF0RE_1RG1LG_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG---_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG---_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LA_0RE1LC_1RF---_1RB0RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RA_0LE1RC_1LF---_1LB0LG_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LC_0RC1LE_1RF0LG_0LC0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RC_0LC1RE_1LF0RG_0RC0LD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_1LB0RE_1RF1RB_1RB0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_1RB0LE_1LF1LB_1LB0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_1LA0LD_1RG1RB_---1LC_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RF_1RA0RD_1LG1LB_---1RC_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_1RE0RC_1RA0LD_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_1LE0LC_1LA0RD_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_15 : ~halts (TM_from_str "1RB0LC_1LB0LC_1RD0LA_0RE0RG_1RF1RD_1LC---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0RC_1LD0RA_0LE0LG_1LF1LD_1RC---_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_16 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD0LB_1RE0RC_0RF0RB_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD0RB_1LE0LC_0LF0LB_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_17 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LD0LC_0RE1LF_1RE0RA_1LD0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0RD0RC_0LE1RF_1LE0LA_1RD0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_18 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LD_1RE0LF_0RB0RC_0LG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RD_1LE0RF_0LB0LC_0RG---_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_19 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---1LG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA1RF_---1RG_1RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE0RD_1LA0RG_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RE0LD_1RA0LG_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1RE1RG_1LA1LE_0RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1LE1LG_1RA1RE_0LG0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_22 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_1LE1LA_0LF---_0RB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_1RE1RA_0RF---_0LB1RA_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RG1LD_0LE1RA_1LA1LE_0RB0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LG1RD_0RE1LA_1RA1RE_0LB0RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3694_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0RD_1LE1RB_0LF1LG_0LC1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0LD_1RE1LB_0RF1RG_0RC1RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
