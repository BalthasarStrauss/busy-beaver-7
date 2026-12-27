(* CTL7D_4018.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4018) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_00 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1RE_0RA1RE_0LG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1LE_0LA1LE_0RG1LF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LE1LD_0RD0LB_1RA1RE_0RC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RE1RD_0LD0RB_1LA1LE_0LC1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_02 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1LB_1RE0RA_0RF0RG_1RA0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1RB_1LE0LA_0LF0LG_1LA0RA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF0RA_0LE1RC_---1RC_1RE1LB_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF0LA_0RE1LC_---1LC_1LE1RB_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4018_04 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LD1RC_1LE0RA_1LF0LC_0LG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1RD1LC_1RE0LA_1RF0RC_0RG0RE_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LB_1RE1LG_0RA1RE_0LC---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RB_1LE1RG_0LA1LE_0RC---_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_06 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LE1RA_1RC---_1RG0LF_1RE0LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1RE1LA_1LC---_1LG0RF_1LE0RE_1RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_07 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RE0LD_0RB1LF_1RA1RC_0LG---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LE0RD_0LB1RF_1LA1LC_0RG---_0RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_08 : ~halts (TM_from_str "1RB1RD_1LC1RC_1LE1RA_1RC---_1RG0LF_1RE0LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_1RE1LA_1LC---_1LG0RF_1LE0RE_1RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD---_1RE0LB_1LB1RA_1LG1LD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0LD---_1LE0RB_1RB1LA_1RG1RD_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_10 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0LF_1LE0LB_1RA1LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0RF_1RE0RB_1LA1RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_11 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_1RA1RA_1LF0RD_1RG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_1LA1LA_1RF0LD_1LG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_12 : ~halts (TM_from_str "1RB1RE_0LC---_1RB1LD_1RE0LA_0RG0RF_1RD0RC_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LB1RD_1LE0RA_0LG0LF_1LD0LC_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LC0LG_1RA0LF_1LB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE1RD_1RC0RG_1LA0RF_1RB1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_14 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RE1LD_1RE0LC_1LC1RF_1LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1LE1RD_1LE0RC_1RC1LF_1RC0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_15 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LG_1RA1LC_0RF1RA_1RG0RC_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RG_1LA1RC_0LF1LA_1LG0LC_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4018_16 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RA_1LE0LG_1LF0LC_1RC0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0LA_1RE0RG_1RF0RC_1LC0RB_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4018_17 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LB_1LF1RG_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RB_1RF1LG_0RA0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_18 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LE_0LA0RE_1LC0LF_1RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RE_0RA0LE_1RC0RF_1LA1RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4018_19 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LB_0RA0LC_0RF0RC_1LC0RG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RB_0LA0RC_0LF0LC_1RC0LG_0LD1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_20 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_21 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LG1LD_0RA0LA_0RF0LF_---1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1RG1RD_0LA0RA_0LF0RF_---1RB_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_1LA1LG_0LF0LB_1RB0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0RD_1RA1RG_0RF0RB_1LB0LB_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4018_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1LD_1LA0LC_0RF0LD_1LB1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1RD_1RA0RC_0LF0RD_1RB1LG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4018_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LC_0LE1LD_1RA1LF_---0LG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RC_0RE1RD_1LA1RF_---0RG_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
