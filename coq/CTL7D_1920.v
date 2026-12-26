(* CTL7D_1920.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1920) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF1LG_0LG0RC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF1RG_0RG0LC_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1920_01 : ~halts (TM_from_str "1RB---_0LC0LA_0RC1LD_1RE0LB_1RB0RF_0RG1RE_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_0LC1RD_1LE0RB_1LB0LF_0LG1LE_1RG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_02 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE1RC_0RG1RF_1RC0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE1LC_0LG1LF_1LC0RG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_03 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE0LB_1RE0RF_0RC1RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1LC_1LE0RB_1LE0LF_0LC1LA_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_04 : ~halts (TM_from_str "1RB---_0LC1RC_1LD0RD_1LE0LF_0RB1RF_1RG0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RD0LD_1RE0RF_0LB1LF_1LG0RD_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_05 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0LE0LA_0LF0LD_1RC1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0RE0RA_0RF0RD_1LC1RG_0LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_06 : ~halts (TM_from_str "1RB---_0RC0LC_1LB1LD_1LE0RA_1RF0LB_0RD0RG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RB1RD_1RE0LA_1LF0RB_0LD0LG_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_0RE0RB_1LF0LE_1LB1LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_0LE0LB_1RF0RE_1RB1RG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1920_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RF_1RE0LG_0RF0RB_1LG1RA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LF_1LE0RG_0LF0LB_1RG1LA_1LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_1RE1LF_1RA1RC_1RB1LG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_1LE1RF_1LA1LC_1LB1RG_1LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_10 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RF_1LE1LA_1LG1LF_0RG0LB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LF_1RE1RA_1RG1RF_0LG0RB_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LD1LE_1RF0LG_0RA1LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LE_0RD1RE_1LF0RG_0LA1RC_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LC1LD_0LE0RB_1RF0LG_0RB0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC1RD_0RE0LB_1LF0RG_0LB0RG_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0LE0RG_1RD0LF_1LE0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LD_0RE0LG_1LD0RF_1RE0RE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RE_1LC1RA_1RE1LF_0LD0LG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LE_1RC1LA_1LE1RF_0RD0RG_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_15 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LE0LB_1LB1LC_0RA1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LF_1RE0RB_1RB1RC_0LA1LG_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_16 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_0LE0LA_0RA0LF_0LB1RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_0RE0RA_0LA0RF_0RB1LG_0RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_17 : ~halts (TM_from_str "1RB---_0RC1RA_1LC0RD_0LG0LE_0LF1LD_1LD0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RC0LD_0RG0RE_0RF1RD_1RD0RC_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_18 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_0LE0LG_1RD0LF_1LE1LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1LA_0RE0RG_1LD0RF_1RE1RF_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1920_19 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RG_0LB0LF_1LD0RB_1RA0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LG_0RB0RF_1RD0LB_1LA0RF_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_20 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RB_0LE1LB_1LA0LG_1LE1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LB_0RE1RB_1RA0RG_1RE1LC_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_21 : ~halts (TM_from_str "1RB---_1LB1RC_0LD1RD_1LE0RA_0LG0LF_1RE0RC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RD1LD_1RE0LA_0RG0RF_1LE0LC_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_22 : ~halts (TM_from_str "1RB---_1LB1RC_1RG1LD_1LE0LE_0LF0LD_1RF0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LG1RD_1RE0RE_0RF0RD_1LF0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_23 : ~halts (TM_from_str "1RB---_1LC0LA_0RG1LD_0LE1LG_1LF0LB_1RG0RC_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LG1RD_0RE1RG_1RF0RB_1LG0LC_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1920_24 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_0RF0RE_1RD0LE_1LB0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_0LF0LE_1LD0RE_1RB0LG_0LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
