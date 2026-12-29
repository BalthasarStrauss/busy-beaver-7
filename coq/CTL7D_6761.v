(* CTL7D_6761.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6761) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RD0LC_1RE0LG_1RF0RG_1LD1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LD0RC_1LE0RG_1LF0LG_1RD1RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LA1LD_1LC1LF_1RD1RE_0LB1RG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RA1RD_1RC1RF_1LD1LE_0RB1LG_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6761_02 : ~halts (TM_from_str "1RB---_0LC1RE_0RD1LC_1RA0LB_0RF1RE_1RG0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LD1RC_1LA0RB_0LF1LE_1LG0RE_1LC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6761_03 : ~halts (TM_from_str "1RB---_0LC1RE_0RD1LC_1RA0LB_0RF1RE_1RG1RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LD1RC_1LA0RB_0LF1LE_1LG1LG_1LC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_04 : ~halts (TM_from_str "1RB---_0LC1RE_0RE0RD_1LA1LF_1LC0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LE0LD_1RA1RF_1RC0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_05 : ~halts (TM_from_str "1RB---_0LC1RG_1RE1LD_1LC0LD_1LB0RF_1LF1LA_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE1RD_1RC0RD_1RB0LF_1RF1RA_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_06 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RD_1LE1LA_0RF1LC_0LA1RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LD_1RE1RA_0LF1RC_0RA1LG_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_0LE1LG_0LF1LD_1RF1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RC0RD_0RE1RG_0RF1RD_1LF1RD_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1RE0LF_0LA1LF_1LE1LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1LE0RF_0RA1RF_1RE1RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_1RE0LF_0LA1LF_1LE1LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_1LE0RF_0RA1RF_1RE1RD_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_10 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RF_0RG0LF_0RC0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LF_0LG0RF_0LC0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6761_11 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RD_1RE1LE_1RF0LD_0RG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LD_1LE1RE_1LF0RD_0LG1LA_1RD0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_12 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE0LF_0RA1LC_0RG0LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RE_1RE0RF_0LA1RC_0LG0RG_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6761_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LD0LE_1RF1RC_0RE1RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RD0RE_1LF1LC_0LE1LA_0LB1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6761_14 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LG_0LE0RB_0LE1LF_1LG0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RG_0RE0LB_0RE1RF_1RG0RF_1RA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_15 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LG_1LE0RB_0RF0LE_1LG0LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RG_1RE0LB_0LF0RE_1RG0RD_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_16 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LE_0LE1LG_1RA1LC_0RD0RB_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD0RE_0RE1RG_1LA1RC_0LD0LB_1RE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_17 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_1LE0LG_0LC0RB_1LD0RE_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_1RE0RG_0RC0LB_1RD0LE_0RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_18 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_1LE0LG_0LC0RB_1LD0RE_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_1RE0RG_0RC0LB_1RD0LE_0RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_19 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_1LE0LG_0LC0RB_1LD0RE_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_1RE0RG_0RC0LB_1RD0LE_0RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_20 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_1LE0LG_0LC0RB_1LD0RE_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_1RE0RG_0RC0LB_1RD0LE_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6761_21 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_1RE0LE_0LC1LF_1RC0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LG_1LE0RE_0RC1RF_1LC0RD_1LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_22 : ~halts (TM_from_str "1RB---_1LB0RC_1LE0LD_1LC1RA_1RF0LC_0RG0RE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1RE0RD_1RC1LA_1LF0RC_0LG0LE_0LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_23 : ~halts (TM_from_str "1RB---_1LB1RC_0LE1RD_1LE0RC_0RD0LF_1RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RE1LD_1RE0LC_0LD0RF_1LC1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6761_24 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0RD_0RF1LE_1LA0LB_1RG0RC_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD0LD_0LF1RE_1RA0RB_1LG0LC_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
