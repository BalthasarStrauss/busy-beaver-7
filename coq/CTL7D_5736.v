(* CTL7D_5736.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5736) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_00 : ~halts (TM_from_str "1RB---_0LC0LA_1LE1LD_1RE0RE_1LG1RF_1LE0RG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1RE1RD_1LE0LE_1RG1LF_1RE0LG_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LC_0RA1LE_0LB---_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RC_0LA1RE_0RB---_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0LB0RA_0RG1LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0RB0LA_0LG1RE_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_03 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_0LE0RC_1LC1RB_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LF0RD_0RE0LC_1RC1LB_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_04 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0LF_0RG1LF_1RE1LB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LC_1RE0RF_0LG1RF_1LE1RB_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_05 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RA_1LE1RF_0LF0LG_1RD0LC_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LA_1RE1LF_0RF0RG_1LD0RC_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE0LA_0LD0RA_1LC0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_0RE0RA_0RD0LA_1RC0LG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5736_07 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RE_1LC0RG_1LE1LF_0LF0RD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LE_1RC0LG_1RE1RF_0RF0LD_1RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0LD1RA_1LE0RF_---0RG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0RD1LA_1RE0LF_---0LG_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RG_0LE1RB_0LD0RA_1LE0RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LG_0RE1LB_0RD0LA_1RE0LB_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LF_1LE0LC_1LA1RD_0RF0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RF_1RE0RC_1RA1LD_0LF0LG_1RC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_11 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RD_1LE1RD_1RB1LF_1LA1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LD_1RE1LD_1LB1RF_1RA1RG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_12 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1LE0LB_0RG0LF_1LE0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1RE0RB_0LG0RF_1RE0RE_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5736_13 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RA_0LE1RB_1LF1RF_1LG0LF_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LA_0RE1LB_1RF1LF_1RG0RF_1LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_14 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LC_0LE0RB_1LA1LC_1RB0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RC_0RE0LB_1RA1RC_1LB0RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_15 : ~halts (TM_from_str "1RB---_1LB1RC_1RF0RD_1LE1LG_0LF0RE_1RA0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LF0LD_1RE1RG_0RF0LE_1LA0RG_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_16 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_1LB1RE_1RD0RE_1LG0LB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_1RB1LE_1LD0LE_1RG0RB_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_17 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LG_1RB0LF_0LC0RA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1RE1RG_1LB0RF_0RC0LA_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_18 : ~halts (TM_from_str "1RB---_1LC0RF_0LB1RD_1LG0RE_0RB---_0RD1RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RB1LD_1RG0LE_0LB---_0LD1LE_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_19 : ~halts (TM_from_str "1RB---_1LC1LE_1LG0RD_1LB1RD_0LA1LF_1RG0LB_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RG0LD_1RB1LD_0RA1RF_1LG0RB_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1LD_1LE0LF_1RF0RF_0RB1LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1RD_1RE0RF_1LF0LF_0LB1RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_21 : ~halts (TM_from_str "1RB---_1LC1RC_1LD1RB_1LF1RE_1LD0RE_0LE1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD1LB_1RF1LE_1RD0LE_0RE1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1RA_0RF0RF_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1LA_0LF0LF_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_23 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RB1RA_0LG0RE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_0LE1RF_0LB1LA_0RG0LE_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5736_24 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1LE0LC_0LC0LE_0RG1RB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB1RD_1RE0RC_0RC0RE_0LG1LB_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
