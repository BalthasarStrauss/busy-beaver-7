(* CTL7D_4917.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4917) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_00 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1LG_1RC0RC_1RF0LF_1LC---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1RG_1LC0LC_1LF0RF_1RC---_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_01 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RD_1LE0LF_1RA0LD_1LD0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0LD_1RE0RF_1LA0RD_1RD0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4917_02 : ~halts (TM_from_str "1RB0RE_0RC1LB_0LD0RD_1LE0LG_1LF1LC_0RG---_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_0RD0LD_1RE0RG_1RF1RC_0LG---_0RA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_03 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD---_1LA0LG_0RE0RF_1LG1RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD---_1RA0RG_0LE0LF_1RG1LF_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_04 : ~halts (TM_from_str "1RB0RE_0RC1RG_0RD0LF_1RE0LA_1LF1RA_1LC0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0LD0RF_1LE0RA_1RF1LA_1RC0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_05 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD1RA_0RE1RA_1LF0LB_0LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD1LA_0LE1LA_1RF0RB_0RB0RE_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_06 : ~halts (TM_from_str "1RB0RE_1LB0RC_---0RD_1LE0RG_1LF0LD_1LA1RA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_---0LD_1RE0LG_1RF0RD_1RA1LA_0LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4917_07 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1LD_1LB0RG_1LB1RF_1LG1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1RD_1RB0LG_1RB1LF_1RG1LG_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_08 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB0RC_0LF0RF_0LG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB0LC_0RF0LF_0RG1LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB1RA_1RF0LB_0RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB1LA_1LF0RB_0LG0RD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB1RA_1RF0LB_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB1LA_1LF0RB_0LG1LB_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LC_1LF0RF_1RG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RC_1RF0LF_1LG1RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_0RF0LD_0LE1LD_0RE0LF_1RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_0LF0RD_0RE1RD_0LE0RF_1LG1RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_1LC0LC_1LD1RF_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA1RD_1RC0RC_1RD1LF_0LG1LB_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4917_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0LE1LG_1RF0LC_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0RE1RG_1LF0RC_0LA0RC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_15 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE1LD_0LB1LE_0LF0RC_1LG0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LE1RD_0RB1RE_0RF0LC_1RG0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_16 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD0LC_0LE0RA_1LF1RA_1RA---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD0RC_0RE0LA_1RF1LA_1LA---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_17 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LE0RD_0RF1LB_1LD1LC_---1RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RE0LD_0LF1RB_1RD1RC_---1LD_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4917_18 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4917_19 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LC_1RE0LA_1RF0LE_0RG---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RC_1LE0RA_1LF0RE_0LG---_1LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_20 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RG_1RA---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LG_1LA---_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_1RF1RA_0LG0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_1LF1LA_0RG0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_22 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_1RF1RG_0LG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_1LF1LG_0RG---_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_23 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF0LE_1RA1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF0RE_1LA1LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4917_24 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_1RF1RA_0LG0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_1LF1LA_0RG0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
