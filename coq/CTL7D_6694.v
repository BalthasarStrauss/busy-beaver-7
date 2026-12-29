(* CTL7D_6694.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6694) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6694_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1LC_1RE0LE_0LF---_0RB1RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LD1RC_1LE0RE_0RF---_0LB1LA_1LF1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6694_01 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_0RA1RB_0RF1LD_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0RD1RC_0LA1LB_0LF1RD_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_02 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RA_1RE0LF_1RF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LA_1LE0RF_1LF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_03 : ~halts (TM_from_str "1RB0LC_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RF1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LF1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LA_0RE---_1RF0RF_1LG1RA_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RA_0LE---_1LF0LF_1RG1LA_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6694_05 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RD1LB_1RE0LA_1LA1RF_0RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_1LD1RB_1LE0RA_1RA1LF_0LG---_1RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6694_06 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0LA_0LE---_1RF1LE_1RA1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0RA_0RE---_1LF1RE_1LA1LG_0LE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RD_0LE0RC_1RF0LD_0LF1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LD_0RE0LC_1LF0RD_0RF1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_08 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LF_1LE0RA_---0LA_1LC1RD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RF_1RE0LA_---0RA_1RC1LD_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_09 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_1LD1LC_0RG1RF_0RE0LA_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE1LA_1RD1RC_0LG1LF_0LE0RA_1RD1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1LD_0LE0RF_1LF1LB_1LG1LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1RD_0RE0LF_1RF1RB_1RG1RA_1LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_11 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1RD_1RE0LG_1LF0RC_1RE0LA_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1LD_1LE0RG_1RF0LC_1LE0RA_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1LF_1LE0RA_1RF0LE_0RG0RD_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD1RF_1RE0LA_1LF0RE_0LG0LD_0RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_1LE1LD_1RF1LG_---0RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LF_1RE1RD_1LF1RG_---0LG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6694_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RF_1LA1LD_1RF0LF_0LG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA0LF_1RA1RD_1LF0RF_0RG0RB_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RF_0RB0LE_0LF1LD_1RC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1LF_0LB0RE_0RF1RD_1LC0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6694_16 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RE1RB_1LF0RG_---1LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA0RD_1LE1LB_1RF0LG_---1RC_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_17 : ~halts (TM_from_str "1RB0LE_0LC1RF_0LC0LD_1LE1LA_1RD0RB_0RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0RC0RD_1RE1RA_1LD0LB_0LD1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_18 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD0RG_0LE0LA_1LF1LE_1LA1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD0LG_0RE0RA_1RF1RE_1RA1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_19 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA0LA_0LF1RE_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RC0LB_0RA0RA_0RF1LE_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RG_1LB0LE_1LF1LE_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0RD0LG_1RB0RE_1RF1RE_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RE_0LA1LD_0RA1LF_---0LG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LE_0RA1RD_0LA1RF_---0RG_1LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RE_0LA1LD_0RA1LF_---0LG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LE_0RA1RD_0LA1RF_---0RG_1LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RA_1LE1RE_0LA0RF_0LC---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LA_1RE1LE_0RA0LF_0RC---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6694_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RF_1LE1RE_0LA0RD_1RB---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LF_1RE1LE_0RA0LD_1LB---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
