(* CTL7D_5463.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5463) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_00 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RE_1LE0LC_1RF0LC_0RG1RF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_0RD0LE_1RE0RC_1LF0RC_0LG1LF_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_01 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LB_0RE0LG_1LF1RE_1LA1LD_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD1RB_0LE0RG_1RF1LE_1RA1RD_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_02 : ~halts (TM_from_str "1RB---_0LC0LF_0RE1RD_1RC1LB_0RF0LD_1LG1RF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LE1LD_1LC1RB_0LF0RD_1RG1LF_1RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LE1RD_0LE0RA_0RD1LB_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RE1LD_0RE0LA_0LD1RB_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_04 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0RD_1RC1LG_0RG0RB_0LB1RE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RE0LD_1LC1RG_0LG0LB_0RB1LE_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_05 : ~halts (TM_from_str "1RB---_0LC1LG_1RG0RD_1LE1RD_1LF1LB_1LC0LA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LG0LD_1RE1LD_1RF1RB_1RC0RA_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_06 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0LD_0LE0RC_1LC1RB_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1LF0RD_0RE0LC_1RC1LB_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_07 : ~halts (TM_from_str "1RB---_0LC1RF_1LD0LC_1RE0LD_1LB1RD_0LE0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD0RC_1LE0RD_1RB1LD_0RE0LG_0LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_08 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RE_0LE1LB_1LD1RC_1LG1LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LE_0RE1RB_1RD1LC_1RG1RB_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB0RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB0LG_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RE_0LD1RA_1LE0RF_1RC0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LE_0RD1LA_1RE0LF_1LC0LG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD1RA_1LE0RC_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD1LA_1RE0LC_0LG0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LF_0RC1LC_1LG1RB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RF_0LC1RC_1RG1LB_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_13 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0RB_0LE0RA_1LF1LA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0LB_0RE0LA_1RF1RA_1RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5463_14 : ~halts (TM_from_str "1RB---_0RC1LC_1LA1RD_1RA0LE_0LD1LF_0RG1LG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RA1LD_1LA0RE_0RD1RF_0LG1RG_0LG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5463_15 : ~halts (TM_from_str "1RB---_0RC1LC_1LA1RD_1RA0LE_0LD1LF_0RG1LG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RA1LD_1LA0RE_0RD1RF_0LG1RG_1LF0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_16 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RE_1LB1LF_0LA0RD_1RE1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LE_1RB1RF_0RA0LD_1LE1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5463_17 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RD_1LE0RF_1LF0LB_0RD0LA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LD_1RE0LF_1RF0RB_0LD0RA_0RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_18 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LA_1LE0LB_0RG0LF_1LE0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RA_1RE0RB_0LG0RF_1RE0RE_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LE_1RC1RB_1RD0LF_0RA0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RE_1LC1LB_1LD0RF_0LA0RG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_20 : ~halts (TM_from_str "1RB---_1LC0LC_0LG1LD_0RE1LB_0LG0RF_0RD1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RG1RD_0LE1RB_0RG0LF_0LD1LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_21 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_1LE0RE_1LF1LA_1LB0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF0RD_1RE0LE_1RF1RA_1RB0RG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_22 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_0RE1LF_1RD1RA_0LG0RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_0LE1RF_1LD1LA_0RG0LD_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_23 : ~halts (TM_from_str "1RB---_1LC1LE_0LA0RD_1LB1RD_1RD1LF_1LG0LB_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RA0LD_1RB1LD_1LD1RF_1RG0RB_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5463_24 : ~halts (TM_from_str "1RB---_1LC1LF_0LB0LD_1RE0RF_1RC1LA_1RG1LE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RB0RD_1LE0LF_1LC1RA_1LG1RE_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
