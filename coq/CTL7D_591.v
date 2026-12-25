(* CTL7D_591.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 591) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_591_00 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA1LB_---1RE_0RF1RF_0LC1RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LA1RB_---1LE_0LF1LF_0RC1LA_1LB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA1LC_0RC0LE_1LF---_1RB0LB_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LA1RC_0LC0RE_1RF---_1LB0RB_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_---0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_591_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LD0LC_1RE1LC_1LF1RG_0RA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RD0RC_1LE1RC_1RF1LG_0LA1LF_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_591_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LF1LD_1LA1RE_0RB1LG_1LD0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RF1RD_1RA1LE_0LB1RG_1RD0RF_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RF0LD_1RE---_1LE0LC_0LB0RG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LF0RD_1LE---_1RE0RC_0RB0LG_1LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LA1RC_---0LE_0LF1LF_1RG1LE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RA1LC_---0RE_0RF1RF_1LG1RE_0LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE1LD_0LC0LE_1RB1LF_1LG0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RE1RD_0RC0RE_1LB1RF_1RG0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE1LD_0LC0LE_1RB1LF_1LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RE1RD_0RC0RE_1LB1RF_1RG0LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE1LD_0LC0LE_1RB1LF_1LG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RE1RD_0RC0RE_1LB1RF_1RG1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LA_1LE1RA_0LF0LB_1RC1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RA_1RE1LA_0RF0RB_1LC1RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_591_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA0LD_0LE0LG_0RC0LF_0RE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LA0RD_0RE0RG_0LC0RF_0LE1RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RD0LC_1RE0RF_1LF1RA_---0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LD0RC_1LE0LF_1RF1LA_---0RG_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_591_13 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LE1LD_1LA0LF_0RA1LF_0LC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RE1RD_1RA0RF_0LA1RF_0RC0RG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_14 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RA1LA_1LE0LG_1LF0LC_1RD---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0LA1RA_1RE0RG_1RF0RC_1LD---_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_15 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RG0LD_1LE1LG_1LF---_1RA0LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0LG0RD_1RE1RG_1RF---_1LA0RC_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_16 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE1LD_1LB0LF_1RA0LG_1RE1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE1RD_1RB0RF_1LA0RG_1LE1RF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_591_17 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RE0LD_0LE1RF_1RA0LG_0RA---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1LE0RD_0RE1LF_1LA0RG_0LA---_1RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_18 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LA1LD_1RE0RF_0LF0RA_0RG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0RA1RD_1LE0LF_0RF0LA_0LG1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_19 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LG1LD_1RE0LC_1RF0RA_0LC---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0RG1RD_1LE0RC_1LF0LA_0RC---_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_20 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA0LD_0LE0RG_1LF1LC_0LC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA0RD_0RE0LG_1RF1RC_0RC0RE_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_21 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RD1LA_0LE0LG_0RF1LE_1RA1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LD1RA_0RE0RG_0LF1RE_1LA1RB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_22 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RE0RA_1LA0LC_0LF0RF_0LG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LE0LA_1RA0RC_0RF0LF_0RG---_1RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_23 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LF1RA_1RE0LF_0RC0LA_1LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RF1LA_1LE0RF_0LC0RA_1RD0RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_591_24 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_1RF0RA_0LC---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_1LF0LA_0RC---_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
