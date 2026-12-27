(* CTL7D_5120.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5120) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_00 : ~halts (TM_from_str "1RB1LE_1LC0LC_1LD1LB_1RA0LF_1RD1RE_---0LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1RD1RB_1LA0RF_1LD1LE_---0RG_0RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1RB0LE_1RF1LB_0RG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1LB0RE_1LF1RB_0LG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RA0LD_1LB0LD_0RE1RF_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LA0RD_1RB0RD_0LE1LF_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LC_0LE1RA_0LF0RB_1LG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RC_0RE1LA_0RF0LB_1RG0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LC_0LE1RA_0LF0RB_1LG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RC_0RE1LA_0RF0LB_1RG0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_05 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD1RC_1LA1RF_1LA0LA_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1LD1LC_1RA1LF_1RA0RA_0LG1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RG_1RA0LA_0LD1LF_1RE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LG_1LA0RA_0RD1RF_1LE0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RF_1LA1RD_1LD0LA_1RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LF_1RA1LD_1RD0RA_1LD1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RF_1LA1RD_1LD0LA_1RD0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LF_1RA1LD_1RD0RA_1LD0LG_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RF_1LA1RD_1LD0LA_1RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD1LF_1RA1LD_1RD0RA_1LD1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_10 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_1LA1RD_1LD0LA_0RG0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1LD1LF_1RA1LD_1RD0RA_0LG0RG_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RG_1LD1RE_1RB0LF_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LG_1RD1LE_1LB0RF_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LG_---0LA_1LA0LC_0LF1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RG_---0RA_1RA0RC_0RF1LE_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5120_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RD1LA_0LE0RD_1RA0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LD1RA_0RE0LD_1LA0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE1LD_1RC0LE_0LD1LA_1LG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE1RD_1LC0RE_0RD1RA_1RG0LD_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_15 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0LC0RC_0RB0LC_0LA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0RC0LC_0LB0RC_0RA1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_16 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RD_1RE0RG_1LA0LE_0RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LD_1LE0LG_1RA0RE_0LC0RG_0RA1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_17 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1RE0LG_1LF0LB_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LG_1LE0RG_1RF0RB_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_18 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LC1RD_1RE0RG_1LA1RE_1LE0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RC1LD_1LE0LG_1RA1LE_1RE0RA_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_19 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LC_0RG0RE_---1RF_1LG0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0RC_0LG0LE_---1LF_1RG0RF_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_20 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LD_1LA1LC_0RC1RB_0LG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RD_1RA1RC_0LC1LB_0RG1LC_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_21 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD---_1LE1RG_1LA0LA_0RD0LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD---_1RE1LG_1RA0RA_0LD0RE_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_22 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RD_1LA0LE_1RG1LD_---0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD1LD_1RA0RE_1LG1RD_---0RG_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5120_23 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RE_1LA1LC_1LA0RA_0LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD1LE_1RA1RC_1RA0LA_0RG0RE_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5120_24 : ~halts (TM_from_str "1RB1LG_0LC---_1RE0LD_1RE1RB_1RF0RC_1LG0RD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LE0RD_1LE1LB_1LF0LC_1RG0LD_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
