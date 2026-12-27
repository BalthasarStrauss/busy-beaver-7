(* CTL7D_5434.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5434) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_00 : ~halts (TM_from_str "1RB---_0LC0RD_0RG1RD_1RE1RF_1LF0LF_1RG0LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LG1LD_1LE1LF_1RF0RF_1LG0RE_0LA1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_01 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LE_1LE1RE_0RG0LF_1LB1LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD1RE_1RE1LE_0LG0RF_1RB1RF_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LC_0LE1LG_1LE0LF_0LA1LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RC_0RE1RG_1RE0RF_0RA1RF_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5434_03 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_0RE1LD_1RF1LC_1RC1RB_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RA_0LE1RD_1LF1RC_1LC1LB_1LE1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1LE0LE_1LG1LF_1LD1RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_1RE0RE_1RG1RF_1RD1LG_0LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5434_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF0LG_1RD1LC_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF0RG_1LD1RC_0RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5434_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF1RC_1RD1LC_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF1LC_1LD1RC_0RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LC_1RF1RA_1RG0RD_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB0RC_1LF1LA_1LG0LD_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0RD_1RA1RB_0RD0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0LD_1LA1LB_0LD0LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0RG_1RA0LG_0RD0RE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0LG_1LA0RG_0LD0LE_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5434_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LB1RB_1RG1RF_1LD1RE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0RB1LB_1LG1LF_1RD1LE_0LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5434_11 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0RD_0RF1LB_1RF0LD_1RG0RA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE0LD_0LF1RB_1LF0RD_1LG0LA_1RE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0LG_1LA0LF_0RB0RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_1RC0RG_1RA0RF_0LB0LG_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_13 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RF_1RE1RB_1LF1LG_0RB1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LF_1LE1LB_1RF1RG_0LB1RA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RB_1RF0LE_1LF0LC_0RG0RC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LB_1LF0RE_1RF0RC_0LG0LC_1LA1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RC0LF_1LD0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LC0RF_1RD0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RF0LF_1LA0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LF0RF_1RA0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RF0LF_1LD0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LF0RF_1RD0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_18 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RG_1RE1LB_0LA1RF_1LD0RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD1LG_1LE1RB_0RA1LF_1RD0LE_1LD0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_19 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RE0RD_1LB1RA_1RC0RF_0RG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_1LE0LD_1RB1LA_1LC0LF_0LG---_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5434_20 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA1RF_1LA0LG_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD0LE_0RA1LF_1RA0RG_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_21 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD1RA_1LE1RG_0LF0LA_1LG---_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0LD1LA_1RE1LG_0RF0RA_1RG---_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_22 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LD1LE_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RD1RE_1RF1RE_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5434_23 : ~halts (TM_from_str "1RB0LB_0RC1RC_1RD0RF_0LE0RA_0LA1LE_1RG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_1LD0LF_0RE0LA_0RA1RE_1LG1RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5434_24 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LC1LA_1RA1RE_1RF0RG_0LC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RC1RA_1LA1LE_1LF0LG_0RC1RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
