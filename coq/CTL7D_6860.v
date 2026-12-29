(* CTL7D_6860.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6860) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6860_00 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1RB_1RE1RB_1LF0LE_1RB1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD1LB_1LE1LB_1RF0RE_1LB1RD_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_01 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RE_0RE0RA_0LB1LF_1RG0RD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD1LE_0LE0LA_0RB1RF_1LG0LD_1LD0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_02 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1LC1RE_1LF1RG_0RG0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LC_1RC1LE_1RF1LG_0LG0RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6860_03 : ~halts (TM_from_str "1RB---_1LC0LA_1RE1RD_0RG0RB_1LF1RC_1RA0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LE1LD_0LG0LB_1RF1LC_1LA0RG_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1RD_1LE0RB_1LA1RF_0RF1LG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1LD_1RE0LB_1RA1LF_0LF1RG_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_05 : ~halts (TM_from_str "1RB---_1LC0LE_0RG1RD_1RA1LE_0RD1LF_0LC0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LG1LD_1LA1RE_0LD1RF_0RC0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_06 : ~halts (TM_from_str "1RB---_1LC0LF_0LG0RD_0RA1RE_1LB0RC_0LE0RC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RG0LD_0LA1LE_1RB0LC_0RE0LC_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_07 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LB_1RF0RE_1RD0RF_0LG0RA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD0RB_1LF0LE_1LD0LF_0RG0LA_1RE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LG0RD_0RA1RE_1LB0RC_0LE0LD_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RG0LD_0LA1LE_1RB0LC_0RE0RD_1LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LG_0RF1RC_0RD1RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_1LA1RG_0LF1LC_0LD1LG_1RC0RD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LC1LD_1LA0LG_1RF0LE_0RF0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC1RD_1RA0RG_1LF0RE_0LF0LB_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA0LG_1RF0RC_1RG0RD_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA0RG_1LF0LC_1LG0LD_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LC_1RE1LG_0RB1LA_1LE0LD_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RC_1LE1RG_0LB1RA_1RE0RD_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6860_13 : ~halts (TM_from_str "1RB---_1LC1LD_0RB0LC_0LE0LD_0RF1LC_1RF1RG_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LB0RC_0RE0RD_0LF1RC_1LF1LG_0LG1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6860_14 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LB_0RE0LC_1RF0LA_1RG0RF_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RB_0LE0RC_1LF0RA_1LG0LF_1RD0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6860_15 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_0LA1RE_0RD0RC_1LG1LF_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_0RA1LE_0LD0LC_1RG1RF_1LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_16 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_0RG0LF_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_0LG0RF_0LA0RC_0LF1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6860_17 : ~halts (TM_from_str "1RB---_1LC1RC_1LD1RB_1LE0LE_1RF0LD_0RF1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD1LB_1RE0RE_1LF0RD_0LF1LG_1LG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_18 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RD0RB_0LF0LF_0LC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0LD0LB_0RF0RF_0RC1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_19 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LA0LF_1LG1RF_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RA0RF_1RG1LF_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_20 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0RA0LF_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0LA0RF_0RF1RG_0RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_21 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LG0LF_1RC0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RG0RF_1LC0LC_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_22 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1RC0LF_0RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1LC0RF_0LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6860_23 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LB_1RB1LE_0LF0RG_1RA0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RB_1LB1RE_0RF0LG_1LA0RB_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6860_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LD_1LA0LF_1LE0RB_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RD_1RA0RF_1RE0LB_0RF1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
