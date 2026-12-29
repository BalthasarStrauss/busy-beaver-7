(* CTL7D_6927.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6927) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_0LC0LF_0RD0RG_1LC1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_0RC0RF_0LD0LG_1RC1LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_0LC0LF_1LF0RG_1LC1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_0RC0RF_1RF0LG_1RC1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6927_03 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_0LE1RC_1RA1LE_1RB0LD_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_0RE1LC_1LA1RE_1LB0RD_0LF1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RE_1LF1LG_0RA1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LE_1RF1RG_0LA1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RA_1RE0RF_1LA---_1LB1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1LA_1LE0LF_1RA---_1RB1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC0RD_1RE0RG_1LF0RB_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC0LD_1LE0LG_1RF0LB_1RA0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6927_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LF_1RE0RC_0LC1RG_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0RF_1LE0LC_0RC1LG_1RA0RA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_08 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD---_1RE0LE_1LA1RC_0LA0LG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD---_1LE0RE_1RA1LC_0RA0RG_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_09 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB0RG_1LA0RE_1LF1RE_0LA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB0LG_1RA0LE_1RF1LE_0RA1LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6927_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RE_1LE1RA_0RF0LA_0LD1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LE_1RE1LA_0LF0RA_0RD1LE_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6927_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RG_1LE1RA_0RF0LA_0LD1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LG_1RE1LA_0LF0RA_0RD1LE_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_12 : ~halts (TM_from_str "1RB0LF_1RC1LC_0LD0RE_---1LE_1RA1LB_0RC1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0RD0LE_---1RE_1LA1RB_0LC1RG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RC_1RE0LG_1LF1LC_0LB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LC_1LE0RG_1RF1RC_0RB1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6927_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RG_0RE1RE_1LE1LF_0RD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0LG_0LE1LE_1RE1RF_0LD0RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_15 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RG_1LD1LE_0LF1LE_0LA0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0LG_1RD1RE_0RF1RE_0RA0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_16 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RG1RD_1LB---_1RF1LA_0RF1RC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_0LG1LD_1RB---_1LF1RA_0LF1LC_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6927_17 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RE0LD_0RB---_1RF1RG_1LA0RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RF_1LE0RD_0LB---_1LF1LG_1RA0LE_1RB1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_18 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LF0RD_1LA0RC_---0LC_1RD0LF_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1RF0LD_1RA0LC_---0RC_1LD0RF_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD0LC_1LA0RF_1LE0RB_---1RD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RD0RC_1RA0LF_1RE0LB_---1LD_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_20 : ~halts (TM_from_str "1RB0LG_0LC1RF_0LE1LD_1LC---_1RF---_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_0RE1RD_1RC---_1LF---_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_21 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE0LD_1RA1LE_1LA1RC_1LF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE0RD_1LA1RE_1RA1LC_1RF0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_22 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LF_0RE0RF_1LF1RB_1LC0LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RF_0LE0LF_1RF1LB_1RC0RA_1RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_23 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RE_1RC---_0LF0RA_1LA0LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LE_1LC---_0RF0LA_1RA0RG_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6927_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD1RF_1LE---_0LA0RA_1RE0RF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD1LF_1RE---_0RA0LA_1LE0LF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
