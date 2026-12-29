(* CTL7D_6794.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6794) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6794_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LA_1LC1LB_0RF0LG_0RG1RF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE1RA_1RC1RB_0LF0RG_0LG1LF_1LB1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_01 : ~halts (TM_from_str "1RB---_0LC0LG_1RC1RD_1LE0RG_1LB0RF_1RE1RF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LC1LD_1RE0LG_1RB0LF_1LE1LF_0LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_02 : ~halts (TM_from_str "1RB---_0LC1LB_0RD1LB_1RE1RF_1RA0RC_0RD1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0LD1RB_1LE1LF_1LA0LC_0LD1LG_1LC0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_03 : ~halts (TM_from_str "1RB---_0LC1LC_1RG1LD_1RE0LE_1LB0LF_1RD0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LG1RD_1LE0RE_1RB0RF_1LD0LG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6794_04 : ~halts (TM_from_str "1RB---_0LC1LD_0RE1LD_1LB0LC_1RF0RG_0RA0RE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_0LE1RD_1RB0RC_1LF0LG_0LA0LE_0LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_05 : ~halts (TM_from_str "1RB---_0LC1RE_0RE0RD_1LA0LD_1LF0RB_0RE0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LE0LD_1RA0RD_1RF0LB_0LE0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_06 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC0LG_0RB0LF_1RC1LD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC0RG_0LB0RF_1LC1RD_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_1RE0LF_0LA1LF_1LE1LD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_1LE0RF_0RA1RF_1RE1RD_0LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_0RE1RA_1LF1LB_0LG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_0LE1LA_1RF1RB_0RG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_09 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LE1RB_0LA1LF_1LE---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_0RE1LB_0RA1RF_1RE---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_10 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1LE_1LE0LG_1LF0LC_1LA1RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1RE_1RE0RG_1RF0RC_1RA1LG_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6794_11 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LF_1RE1LG_1LC1RA_0LE0LC_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD0RF_1LE1RG_1RC1LA_0RE0RC_1LG1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6794_12 : ~halts (TM_from_str "1RB---_0RC0RF_0LC1RD_1RE1LE_1RF0LD_0RG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RC1LD_1LE1RE_1LF0RD_0LG1LA_1RD0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RD_0LE0LG_1LF0LC_1RF1RA_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LD_0RE0RG_1RF0RC_1LF1LA_1LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_14 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RF_0LE1LG_1RF1RD_1LB0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LF_0RE1RG_1LF1LD_1RB0RB_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6794_15 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RE_1RE1RF_0LF0RC_1RA1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LE_1LE1LF_0RF0LC_1LA1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6794_16 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RG_1RE0LE_0LC1LF_1RC0LD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LG_1LE0RE_0RC1RF_1LC0RD_1LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_17 : ~halts (TM_from_str "1RB---_0RC1RB_1RD1RG_1LE1RG_1LC0LF_0LG1LD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD1LG_1RE1LG_1RC0RF_0RG1RD_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_18 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RC_1LC1RE_1LF1RG_0RG0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LC_1RC1LE_1RF1LG_0LG0RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_19 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LG_1LE0RB_0RF0LE_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RG_1RE0LB_0LF0RE_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_20 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LF_1LE1LG_0LA1LE_1LF0LE_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RF_1RE1RG_0RA1RE_1RF0RE_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_21 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0LG_0RE1LG_1LF0LF_1LD0RB_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD0RG_0LE1RG_1RF0RF_1RD0LB_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_22 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LE_0LE1LG_1RA1LC_0RD0RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD0RE_0RE1RG_1LA1RC_0LD0LB_1RE1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_23 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_1LE0LG_0LC0RB_1LD0RE_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_1RE0RG_0RC0LB_1RD0LE_0RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6794_24 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0RD_0RF1LE_1LA0LB_1RG0RC_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD0LD_0LF1RE_1RA0RB_1LG0LC_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
