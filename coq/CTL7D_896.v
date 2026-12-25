(* CTL7D_896.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 896) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1RE0LG_1RF0RD_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1LE0RG_1LF0LD_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_896_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LB_0RE0LG_1RF1RC_1LC0RB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LD1RB_0LE0RG_1LF1LC_1RC0LB_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_03 : ~halts (TM_from_str "1RB---_0LC1LC_0LD0LB_1RE0RA_1RF0RC_0RG1RD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD0RB_1LE0LA_1LF0LC_0LG1LD_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_04 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE1LC_1LE1RF_1RC0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE1RC_1RE1LF_1LC0LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_896_05 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LC_1RE0LB_1RA0RF_0RG1RE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RC_1LE0RB_1LA0LF_0LG1LE_1LC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_06 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RA_0RE1RD_1LE1RF_1RC0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LA_0LE1LD_1RE1LF_1LC0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_07 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LG_1RE0LG_1RF1RA_1LG0RD_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RG_1LE0RG_1LF1LA_1RG0LD_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RD_1LE1RD_0LF1LF_0LG1LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LD_1RE1LD_0RF1RF_0RG1RB_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_896_09 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1LG0RB_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1RG0LB_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_10 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1LG_1LD0LE_0LA1RA_1LD0RB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1RG_1RD0RE_0RA1LA_1RD0LB_0LG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0LE0LD_1RF0LC_1RE0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_0RE0RD_1LF0RC_1LE0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0LE0LF_1RA0LC_1RG0LG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RC1RD_0RE0RF_1LA0RC_1LG0RG_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0LE_0LF0LB_0RA0LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0RE_0RF0RB_0LA0RC_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_14 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RF_1LE1RC_1LF0LG_0LB0LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_0LD0LF_1RE1LC_1RF0RG_0RB0RE_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_15 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA0LB_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA0RB_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_16 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LG_1LE0RD_0LB1LA_0LE1LC_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RG_1RE0LD_0RB1RA_0RE1RC_0LG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_17 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RF_1LE0RA_1LG0LF_0LE1LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0LF_1RE0LA_1RG0RF_0RE1RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_18 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RG_0LE0LD_1RF0LC_1LC0LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LG_0RE0RD_1LF0RC_1RC0RE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_19 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RG_0LE0LD_1RF0LC_1RE0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LG_0RE0RD_1LF0RC_1LE0RD_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_20 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1LE1RG_1RC0LF_1LE0LF_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LE_1RE1LG_1LC0RF_1RE0RF_0LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_896_21 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RD_0LE1LD_0LF1RC_1RF0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD0LD_0RE1RD_0RF1LC_1LF0LG_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_22 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LD_0RE1LE_1RF0LC_0RG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RD_0LE1RE_1LF0RC_0LG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_23 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_0LE0LD_1RF0LC_1LC0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LG_0RE0RD_1LF0RC_1RC0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_896_24 : ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_0RA0LF_1RG1RB_1RB0LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RC0RD_0LA0RF_1LG1LB_1LB0RE_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
