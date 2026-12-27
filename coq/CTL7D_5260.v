(* CTL7D_5260.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5260_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE1LG_0LF1RA_1RA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_1RE1RG_0RF1LA_1LA0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5260_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE0RA_1LC1RF_1RG0RE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RB_1LE0LA_1RC1LF_1LG0LE_0LF0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_02 : ~halts (TM_from_str "1RB---_0LC1LE_1LE1LD_1RB0RG_0LF1LB_1RG0LA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1RE1RD_1LB0LG_0RF1RB_1LG0RA_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_03 : ~halts (TM_from_str "1RB---_0LC1LF_0RD0LB_1RE1RG_1RA1RC_1LB0LE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_0LD0RB_1LE1LG_1LA1LC_1RB0RE_1LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_04 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RD_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RF_1LB0LC_1LD1LG_0LG1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LF_1RB0RC_1RD1RG_0RG1LG_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RF_0LB1LE_1RA1RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_0RE0LF_0RB1RE_1LA1LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_07 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1RE1RF_1LF0LD_1RB0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1LE1LF_1RF0RD_1LB0RC_1RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_08 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RA_1RE1LD_1LF0LG_1RB0LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LA_1LE1RD_1RF0RG_1LB0RE_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_09 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RA_0LE1RF_1LF1RF_1RE0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1LA_0RE1LF_1RF1LF_1LE0RG_1LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_0RA0LF_1LC0RE_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_0LA0RF_1RC0LE_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_11 : ~halts (TM_from_str "1RB---_1LB1RC_0LF0RD_0RB0LE_1LC0RG_1LG1LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RF0LD_0LB0RE_1RC0LG_1RG1RE_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5260_12 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1RD_0RC1RC_1RF1RB_1LG1RF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LE1LD_0LC1LC_1LF1LB_1RG1LF_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5260_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0RB0LB_0LG1RF_0RE0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RA_0LB0RB_0RG1LF_0LE0LF_1RG1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_0LE1RD_1LB1LE_1RB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_0RE1LD_1RB1RE_1LB0LG_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_0LE0LG_0RA0LE_1RD0RE_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_0RE0RG_0LA0RE_1LD0LE_0RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_1RC0LG_0RE1RF_0LB1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_1LC0RG_0LE1LF_0RB1LE_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5260_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_0LE0RD_0LG1LF_1LE0LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LC_0RE0LD_0RG1RF_1RE0RE_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_18 : ~halts (TM_from_str "1RB---_1LC1LE_1RD1LD_1RE0LG_0RF0RC_0RB0RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD1RD_1LE0RG_0LF0LC_0LB0LA_0RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5260_19 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1LA1LG_1RA0RF_0RF0RB_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1RA1RG_1LA0LF_0LF0LB_0RE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_20 : ~halts (TM_from_str "1RB---_1LC1RE_1LE0LD_1LA0LF_1LD0RG_1RF1LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RE0RD_1RA0RF_1RD0LG_1LF1RC_1RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_21 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1LE1LG_0LF1RC_0RA0RG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1RE1RG_0RF1LC_0LA0LG_0LG0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_22 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_1RB0RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_1LB0LG_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5260_23 : ~halts (TM_from_str "1RB---_1RC0LA_0LD0RB_1LB1LE_1LF0RC_0LG0RD_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_0RD0LB_1RB1RE_1RF0LC_0RG0LD_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5260_24 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LF_0RE1LB_1RF1RA_1RG0LC_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RF_0LE1RB_1LF1LA_1LG0RC_1RF1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
