(* CTL7D_6229.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6229) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_00 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0LE_0LE0LC_0RG0RF_1LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0RE_0RE0RC_0LG0LF_1RC0RF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6229_01 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LE1LD_1LB1LF_1LF---_0RG0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1RE1RD_1RB1RF_1RF---_0LG0RG_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_02 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_0RD1LE_1LB0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0LE1RF_0LD1RE_1RB0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_03 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB1LE_0LD0LF_1LE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB1RE_0RD0RF_1RE0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RD0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RA1RE_0RB0RF_0LD0RD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1RC_0RA1LE_0LB1LF_1RG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD1LC_0LA1RE_0RB1RF_1LG0RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6229_06 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_1RF0LG_0LF0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_1LF0RG_0RF0LA_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6229_07 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD1LF_0RB0LE_0LF0LD_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD1RF_0LB0RE_0RF0RD_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_08 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0RE---_1LF0LA_1LG1LE_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0LE---_1RF0RA_1RG1RE_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_09 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_1LE1RE_1LF---_1LG0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_1RE1LE_1RF---_1RG0RA_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6229_10 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_1LF0LA_1RF0LD_1LF0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LE_1RF0RA_1LF0RD_1RF0LG_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_11 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0RB1LE_---1LF_1LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_0LB1RE_---1RF_1RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_12 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LB_1LE0RD_1LG0LF_0LA0RB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RB_1RE0LD_1RG0RF_0RA0LB_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_13 : ~halts (TM_from_str "1RB1RC_0RC1LB_0LD0RG_1RC1LE_1RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_0RD0LG_1LC1RE_1LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_14 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LC1LD_1LE0RB_1RA0LF_0LG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RC1RD_1RE0LB_1LA0RF_0RG---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_15 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_0RG1LA_0RF0RE_0RB---_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_0LG1RA_0LF0LE_0LB---_1RG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_16 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_17 : ~halts (TM_from_str "1RB1RD_0LC---_0LD1LD_0RE0LG_0LA0RF_1RE0RG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0RD1RD_0LE0RG_0RA0LF_1LE0LG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_18 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE1RA_1RC---_0LF1RE_0LC1LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0RE1LA_1LC---_0RF1LE_0RC1RG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_19 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LE1RA_1RC---_1LF0RE_1LG0LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RE1LA_1LC---_1RF0LE_1RG0RA_0RF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_20 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_1LD0LC_0RF0RE_1RG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_1RD0RC_0LF0LE_1LG0RD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_21 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_1LD0LC_0RF0RE_1RG0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_1RD0RC_0LF0LE_1LG0RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_22 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1LE---_1LE0LC_0RG0RF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1RE---_1RE0RC_0LG0LF_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_23 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LF1RE_0RG0LA_0RB0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RF1LE_0LG0RA_0LB0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6229_24 : ~halts (TM_from_str "1RB1RE_0RC0RB_0RD0LF_0LE---_1RF1LB_1LF1LG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_0LD0RF_0RE---_1LF1RB_1RF1RG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
