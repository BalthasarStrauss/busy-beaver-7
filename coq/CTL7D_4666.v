(* CTL7D_4666.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4666) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RF0LD_1LA0RF_0RG0LB_1RG1RF_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LF0RD_1RA0LF_0LG0RB_1LG1LF_1RB1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_01 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_1LB0LB_0RF1RG_0RA0LG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LE1RD_1RB0RB_0LF1LG_0LA0RG_0LC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_02 : ~halts (TM_from_str "1RB---_0LC1RA_1LD0LC_0RE0LB_0RF1RD_1LB0RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_1RD0RC_0LE0RB_0LF1LD_1RB0LG_1LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RF_1LB0RE_1LD0LE_1RC1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LF_1RB0LE_1RD0RE_1LC1LG_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0RE---_1LG0LC_0RF0RE_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0LE---_1RG0RC_0LF0LE_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_05 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_1LE0LB_0RG1LF_1LD0LE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RA_1RE0RB_0LG1RF_1RD0RE_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_06 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC1LE_1RF1RB_1RG1RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC1RE_1LF1LB_1LG1LF_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RE1RG_0RA0RF_1RF1RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LE1LG_0LA0LF_1LF1LB_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC0LG_1RA1RF_1RC0RB_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0RD_1RC0RG_1LA1LF_1LC0LB_0LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_09 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1RC_1RB1LE_0LC0LD_0RB1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1LC_1LB1RE_0RC0RD_0LB1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_0LB0LC_1RF0LE_1RF0RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0RD_0RB0RC_1LF0RE_1LF0LB_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_11 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RA_1LE1RF_1RD0LG_1RD1LB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LA_1RE1LF_1LD0RG_1LD1RB_0LB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_12 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_0RG0LE_0RD1LB_1RG0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_0LG0RE_0LD1RB_1LG0RF_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_13 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LF_0RE0LB_1LB1RE_1LC1LF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RF_0LE0RB_1RB1LE_1RC1RF_1RA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_14 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0RD_1LE0RC_0LC0LG_1RD0LF_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RF0LD_1RE0LC_0RC0RG_1LD0RF_1LG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_15 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1LE_1LC---_1RF0LE_1RF0RB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1RE_1RC---_1LF0RE_1LF0LB_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4666_16 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RB_1RF0LE_1LD0LF_0LG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LB_1LF0RE_1RD0RF_0RG1RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_17 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0LE0LG_0LG1LF_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0RE0RG_0RG1RF_0RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4666_18 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA0LF_0LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA0RF_0RB---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RB_1LA0LE_0LG0LF_0RC1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LB_1RA0RE_0RG0RF_0LC1RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RG_1LE1LD_1LA0LE_1RB1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD0LG_1RE1RD_1RA0RE_1LB1RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_21 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA0LG_0LA1LF_0RC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA0RG_0RA1RF_0LC1RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_22 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA0RF_0LA1LE_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA0LF_0RA1RE_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_23 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1LD_1RA1LF_0RB1LE_0RG0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC1RD_1LA1RF_0LB1RE_0LG0LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4666_24 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RA_1LE0LG_1LB0LC_1RE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LA_1RE0RG_1RB0RC_1LE0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
