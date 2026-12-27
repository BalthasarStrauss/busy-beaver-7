(* CTL7D_4317.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4317_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0RA_0LC0LE_1RG1RC_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE0LA_0RC0RE_1LG1LC_1RC1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4317_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1LE1LA_1LF0LE_1RF0RD_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1RE1RA_1RF0RE_1LF0LD_0LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1LE0LC_1RF1LA_1LC0RB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_1RE0RC_1LF1RA_1RC0LB_1LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1LA1RC_0RF1RF_1LB0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD0RB_1RA1LC_0LF1LF_1RB0LG_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_04 : ~halts (TM_from_str "1RB---_1LC1RA_1LE1RD_1RC0RB_1RF0LE_1LG0RC_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1RE1LD_1LC0LB_1LF0RE_1RG0LC_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LA0LD_1RE1LG_0RF0RG_0RB1RD_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RA0RD_1LE1RG_0LF0LG_0LB1LD_0LC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4317_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RG0LD_1LE1RF_0LF0LB_0RC0RA_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LG0RD_1RE1LF_0RF0RB_0LC0LA_0LD1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LE0RB_1RB1RF_0RA1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RE0LB_1LB1LF_0LA1RG_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE1LD_1RB0RG_1RA1RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE1RD_1LB0LG_1LA1LG_1RE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_09 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1LB0RD_0RG1RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1RB0LD_0LG1LB_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1RB0RD_0RG0LG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1LB0LD_0LG0RG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_11 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_1RA0LF_0LE1RD_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_1LA0RF_0RE1LD_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_0LB0LC_1RF0LE_1RF0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0RD_0RB0RC_1LF0RE_1LF0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_14 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RF_1LD0LE_1RA0LF_1RE0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD0LF_1RD0RE_1LA0RF_1LE0RG_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1RE1LD_0RB0LF_0LD1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_1LE1RD_0LB0RF_0RD1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4317_16 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_0RE0RA_1LF0LD_0RG0LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_0LE0LA_1RF0RD_0LG0RG_1RB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_0RE0LF_1LG0LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_0LE0RF_1RG0RF_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_18 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RB_1LE1RF_0LA0LF_1LC0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD1LB_1RE1LF_0RA0RF_1RC0RG_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4317_19 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RA_1LG0LE_0LF0LE_1RD1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LA_1RG0RE_0RF0RE_1LD1RF_0LA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_20 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RE_0RC1LD_1RB0LF_1RA0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LE_0LC1RD_1LB0RF_1LA0RG_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_21 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_0RG0LE_1RB0LF_1LE0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LD_0LG0RE_1LB0RF_1RE0RE_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_22 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LE0LD_1LF0RC_1RB0LC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_0RE0RD_1RF0LC_1LB0RC_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4317_23 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RF0LE_0LD1LC_1LB0LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LF0RE_0RD1RC_1RB0RG_0RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4317_24 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RC_1LE1RB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LC_1RE1LB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
