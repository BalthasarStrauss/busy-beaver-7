(* CTL7D_3279.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3279) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_00 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RG_1RE---_1LA0LF_0LE1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0LG_1LE---_1RA0RF_0RE1RF_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_01 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA0LB_0LC0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA0RB_0RC0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_02 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LE_1RE0LF_1LA0LG_1LC1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_0LD0RE_1LE0RF_1RA0RG_1RC1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_03 : ~halts (TM_from_str "1RB1LF_1LC---_0RE0LD_1RE0LC_1LD0RA_0RG0RD_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LE0RD_1LE0RC_1RD0LA_0LG0LD_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_04 : ~halts (TM_from_str "1RB1LF_1LC---_1LE0LD_1RE0LG_0RF0LF_1LB0RD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RE0RD_1LE0RG_0LF0RF_1RB0LD_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_05 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RB1LD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LB1RD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_06 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RD1LA_1LF0RE_0RC0RA_1RD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LD1RA_1RF0LE_0LC0LA_1LD1RG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3279_07 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RE1LD_1LB0LA_---1RF_1LB1RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0LE1RD_1RB0RA_---1LF_1RB1LG_1RC1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3279_08 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD0LB_1RE0RD_1LA0RC_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1LD0RB_1LE0LD_1RA0LC_1RE1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1LG_1RA0LG_1RF1RB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1RG_1LA0RG_1LF1LB_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_0LE1LC_1RE0RA_1LA0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_0RE1RC_1LE0LA_1RA0RG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_11 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LG0LD_0RE1RB_1RF1LC_1LA0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RG0RD_0LE1LB_1LF1RC_1RA0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1LD0RC_0LA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1RD0LC_0RA0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1LC_1RB0LG_1RB0RF_0LF0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD1RC_1LB0RG_1LB0LF_0RF0LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_14 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RF_1RA0LE_1RE1LF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LG_1RE0LF_1LA0RE_1LE1RF_1LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_15 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LF_1RE0RC_1LB1RG_1LC0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RF_1LE0LC_1RB1LG_1RC0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LC_0LA1LE_1RE0RA_0LB0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD1RC_0RA1RE_1LE0LA_0RB0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_17 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0RD_1LC0RE_0LA1LE_0LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0LD_1RC0LE_0RA1RE_0RB0RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_18 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RD_1LD1RB_---0LA_0LG0LE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LD_1RD1LB_---0RA_0RG0RE_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_19 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RG_1RE0LD_1LF0RC_0LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LG_1LE0RD_1RF0LC_0RC0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3279_20 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0RG_0RE---_1LF0RA_1LA0LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0LG_0LE---_1RF0LA_1RA0RA_1LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_21 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LA_0RE1RD_1RF0LA_1LG0RE_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RA_0LE1LD_1LF0RA_1RG0LE_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_22 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0RA_1LA0LB_---1LF_1RG1LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0LA_1RA0RB_---1RF_1LG1RD_1LC1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF0LB_0LG0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF0RB_0RG0LA_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3279_24 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LA_1LE0RF_0LF0LD_0RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD0RA_1RE0LF_0RF0RD_0LA0RE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
