(* CTL7D_6683.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6683) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RG_---0LE_1RA1LE_1LG1LA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LG_---0RE_1LA1RE_1RG1RA_0LD1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1LE1RF_0LA---_0LA0RD_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LA_1RE1LF_0RA---_0RA0LD_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1LB0RC_1RD0LF_1LA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1RB0LC_1LD0RF_1RA0RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE1LD_1LC---_1LA1RF_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE1RD_1RC---_1RA1LF_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LF0RD_1LE0RC_0RB0LA_1RD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1RF0LD_1RE0LC_0LB0RA_1LD0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6683_06 : ~halts (TM_from_str "1RB0LG_0LC1LC_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_07 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LE1LD_1LF1LD_0RG1RB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RE1RD_1RF1RD_0LG1LB_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6683_08 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_1RA0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_1LA0RA_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_09 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LE1RD_0RC0RA_1LF---_0RA0LA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RE1LD_0LC0LA_1RF---_0LA0RA_0RF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_10 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LA1LA_0RF0RE_1RF0LB_1RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RA1RA_0LF0LE_1LF0RB_1LA0LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6683_11 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1RB---_1LF1RF_0RG1LB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1LB---_1RF1LF_0LG1RB_1RE0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6683_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD0LC_0LE0RB_1RF1LA_1LF0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LD0RC_0RE0LB_1LF1RA_1RF0RB_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_13 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_0RG1RE_1RF0RD_0LA1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_0LG1LE_1LF0LD_0RA1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6683_14 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RF_0LF1LE_1LF0LB_0LA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LF_0RF1RE_1RF0RB_0RA1LB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_15 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RD1LB_1RE1RA_1LD1RF_0RD---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LD1RB_1LE1LA_1RD1LF_0LD---_1RC0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_16 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RC0RD_1RE---_0RF0RA_0LG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_1LC0LD_1LE---_0LF0LA_0RG1RG_0RB1LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6683_17 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0LE_0RC1LC_1RF---_1LG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD0RE_0LC1RC_1LF---_1RG1RD_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_18 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LC0LD_1RE0LG_0RF---_1RA1LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RC0RD_1LE0RG_0LF---_1LA1RG_1LD0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6683_19 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE1LD_1LB1RF_---1RD_0RA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE1RD_1RB1LF_---1LD_0LA0LG_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1LB_1LB0RF_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1RB_1RB0LF_1LG0LA_0LD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_21 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD0RA_1LE0LE_0LF1LA_---0LE_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_0LD0LA_1RE0RE_0RF1RA_---0RE_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_22 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD---_1LE0LE_0RG0RF_1LC0LB_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD---_1RE0RE_0LG0LF_1RC0RB_0RD1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD0RA_1LE0LE_0LD0LF_1LB---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0LD0LA_1RE0RE_0RD0RF_1RB---_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6683_24 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RF_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
