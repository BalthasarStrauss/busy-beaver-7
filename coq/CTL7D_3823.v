(* CTL7D_3823.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3823) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_01 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RC_1LE1LE_1RF1LA_---0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LC_1RE1RE_1LF1RA_---0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RG_0RE1LF_1LC---_1LG0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LG_0LE1RF_1RC---_1RG0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LC1RD_1LA1RE_1RF---_1RD0RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RC1LD_1RA1LE_1LF---_1LD0LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_04 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LB0RD_1LE1RB_1LF0LF_0LA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RB0LD_1RE1LB_1RF0RF_0RA0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_05 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RE_1LF0LC_0RF0LA_0RA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LE_1RF0RC_0LF0RA_0LA1RD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_06 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0LC_1LE1RD_1LA1LF_---1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0RC_1RE1LD_1RA1RF_---1RA_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_07 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LF_1RA0LE_---0LF_0RC1LC_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RF_1LA0RE_---0RF_0LC1RC_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RC_1RG1LE_---1LF_1RA0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LC_1LG1RE_---1RF_1LA0RD_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_09 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RG1LE_---1LF_0LA1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LG1RE_---1RF_0RA1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_10 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RE1LE_---0LF_0RB1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LE1RE_---0RF_0LB1RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_11 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LE_1LE0RA_0LF0LE_0RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1RE_1RE0LA_0RF0RE_0LG1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_12 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RA_0LE1LD_1LB1LE_---1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LA_0RE1RD_1RB1RE_---1LG_1LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1LC---_1RA1RG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1RC---_1LA1LG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1LE0LD_1LF0LB_1LG0RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_---1RD_1RE0RD_1RF0RB_1RG0LF_1LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_15 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LA_1LC1RF_---0RD_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD0RA_1RC1LF_---0LD_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_16 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LB0RF_0LA0RC_1RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1LE0RD_1RB0LF_0RA0LC_1LD0LG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3823_17 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LB_1LE0RF_0LF1RA_1RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RB_1RE0LF_0RF1LA_1LA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_18 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1RF_1LE0LE_0LF0LD_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD1LF_1RE0RE_0RF0RD_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_19 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LC1LD_1RA1LE_1LD0LF_1LG0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RC1RD_1LA1RE_1RD0RF_1RG0RD_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_20 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LA_1RE1LF_1LF1RC_0RA0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1LD0RA_1LE1RF_1RF1LC_0LA0RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3823_21 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0RG_0LE0LF_1RA1LF_1RD0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0LG_0RE0RF_1LA1RF_1LD0RD_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3823_22 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD1LF_1RB0LD_1LC0RG_0LC1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LE_1RD1RF_1LB0RD_1RC0LG_0RC1RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_23 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RF0LD_1LE0LA_0LB0RB_1RD1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0LF0RD_1RE0RA_0RB0LB_1LD1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3823_24 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD1LB_0LE1LG_1RF0LC_0RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RD1RB_0RE1RG_1LF0RC_0LA0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
