(* CTL7D_6859.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6859) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RC1LD_1LE0RG_0RF1LD_1LB1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LC1RD_1RE0LG_0LF1RD_1RB1LF_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LG0RD_1LE0RF_1RE1LD_0RA1RC_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RG0LD_1RE0LF_1LE1RD_0LA1LC_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6859_02 : ~halts (TM_from_str "1RB---_0LC0RE_0RE0LD_1LB0LG_1RF0LG_0RD0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LE0RD_1RB0RG_1LF0RG_0LD0LG_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_03 : ~halts (TM_from_str "1RB---_0LC0RE_0RF1RD_1LE0LF_1RG0LF_1RA1LD_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LF1LD_1RE0RF_1LG0RF_1LA1RD_0LC1LE") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6859_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RB0RD_1RE1RA_1LF0RC_0LG0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LB0LD_1LE1LA_1RF0LC_0RG0RE_1LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LC_1LE0RG_1RF0LF_0RA1LB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LD0RC_1RE0LG_1LF0RF_0LA1RB_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_06 : ~halts (TM_from_str "1RB---_0LC1RD_0RD1LA_1LE0RB_0RD0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LD1RA_1RE0LB_0LD0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LA0LC_1LE0RG_0RD0LF_1RG1LC_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RA0RC_1RE0LG_0LD0RF_1LG1RC_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_08 : ~halts (TM_from_str "1RB---_0LC1RE_0RE0LD_1LA0LD_1LF0RB_0RE0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LE0RD_1RA0RD_1RF0LB_0LE0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_09 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_1LA0RF_1LE0RB_1LF0LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_1RA0LF_1RE0LB_1RF0RG_1LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_10 : ~halts (TM_from_str "1RB---_0LC1RF_0RF0RD_0LE1LG_1LA0LE_1LC0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0LF0LD_0RE1RG_1RA0RE_1RC0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6859_11 : ~halts (TM_from_str "1RB---_0LC1RG_0RA1RD_1RE0LE_0LF0RF_1RC1LB_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0LA1LD_1LE0RE_0RF0LF_1LC1RB_1RG0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_12 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE0RE_1LB1LA_1RG0LD_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LF_0RE0LE_1RB1RA_1LG0RD_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_13 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RG_1LE1RA_0LF0LE_1LB0LB_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LG_1RE1LA_0RF0RE_1RB0RB_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LB0RA_1LC1LA_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RB0LA_1RC1RA_1LC1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_15 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LD0RE_1LF1RC_1LG1RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RD0LE_1RF1LC_1RG1LE_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_16 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_1RE0LE_1RA0RF_1LC0LG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_1LE0RE_1LA0LF_1RC0RG_1RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_17 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RC_1LD0RE_1RC1LF_0LE0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LC_1RD0LE_1LC1RF_0RE0RG_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_18 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_1RE1LB_1RF1RD_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_1LE1RB_1LF1LD_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6859_19 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1LE1LD_1LA0RC_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_1RE1RD_1RA0LC_1RF0RG_0RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_20 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LC_0LE0LG_1LF0LC_1RF1RA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RC_0RE0RG_1RF0RC_1LF1LA_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6859_21 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RE_1RE1RF_0LF0RC_1RA1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_0LD0LE_1LE1LF_0RF0LC_1LA1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_22 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RF_0LE1LG_1RF0LG_1LB0LB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LF_0RE1RG_1LF0RG_1RB0RB_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6859_23 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RD_1LB1LG_1RF0LE_0LG0LB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LD_1RB1RG_1LF0RE_0RG0RB_0LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6859_24 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RG_1RE0LE_0LC1LF_1RC0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LG_1LE0RE_0RC1RF_1LC0RD_1LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
