(* CTL7D_1499.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1499) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_00 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RE0LD_1LB1RG_1RD0LB_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LE0RD_1RB1LG_1LD0RB_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LC_1RE0RC_1LF1RG_1LB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RC_1LE0LC_1RF1LG_1RB0RF_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1499_02 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_1RE1RG_1LB0RB_1RD0LB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LA_1LE1LG_1RB0LB_1LD0RB_0LF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1499_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1RE0RA_1RF1LB_0LB1LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1LE0LA_1LF1RB_0RB1RG_1RF0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_04 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LF_1RE1RB_1RF1LE_1LC0LG_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RF_1LE1LB_1LF1RE_1RC0RG_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_05 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LG_1LE0RF_1RB0LF_0RG0LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RG_1RE0LF_1LB0RF_0LG0RE_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_06 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LE_0RE1LC_1RF0RG_1RA0LD_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RE_0LE1RC_1LF0LG_1LA0RD_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_07 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RG_0LE0LD_1RA1LF_1LG0LF_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LG_0RE0RD_1LA1RF_1RG0RF_0RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_08 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RF_1RE1LB_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LF_1LE1RB_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_09 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LC_0LE1LD_1RA1LC_0RD0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RC_0RE1RD_1LA1RC_0LD0LG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_1LB1LE_0RG0LD_1RC1RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_1RB1RE_0LG0RD_1LC1LE_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_11 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RC_1LE1LD_0RF0RG_0RA1RF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LC_1RE1RD_0LF0LG_0LA1LF_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF1LE_1RB0LF_1RA0LE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RF1RE_1LB0RF_1LA0RE_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LD_1LE0RF_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RD_1RE0LF_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_15 : ~halts (TM_from_str "1RB---_1RC1LB_0LD1LE_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0RD1RE_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_16 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LC_1RE1LD_1LF1RG_1LC0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD1RC_1LE1RD_1RF1LG_1RC0RF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_17 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_1LE0LB_1RF0RF_0RG0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_1RE0RB_1LF0LF_0LG0RG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_18 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RA_0LE0RE_1RG1LF_1LD0LF_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LA_0RE0LE_1LG1RF_1RD0RF_0LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_19 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LB_0LE1RE_1RF0RA_1LF0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RB_0RE1LE_1LF0LA_1RF0RG_1RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_20 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1LB0LD_0RG1RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1RB0RD_0LG1LA_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_21 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LF0LE_0LC0LB_1RB0RE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RF0RE_0RC0RB_1LB0LE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_22 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RG_1LB0LE_1RD1LF_1RF0LD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD1LG_1RB0RE_1LD1RF_1LF0RD_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1499_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RA_0RE0LD_1LF0RB_1RE1RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LA_0LE0RD_1RF0LB_1LE1LG_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1499_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LB_0LE0LE_1RA0LF_0LD0RA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RB_0RE0RE_1LA0RF_0RD0LA_0LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
