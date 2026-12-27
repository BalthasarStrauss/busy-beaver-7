(* CTL7D_5786.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5786) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_00 : ~halts (TM_from_str "1RB---_0LC0LF_1LF1RD_1RE0RA_1LB0RG_0RG0LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RF1LD_1LE0LA_1RB0LG_0LG0RE_1LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_01 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_1LA1LE_0LB1LF_1LB0LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_1RA1RE_0RB1RF_1RB0RG_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_0RC1LA_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_0LC1RA_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_03 : ~halts (TM_from_str "1RB---_0LC1RG_1LD0RC_0LE0LD_1LF0RG_0RG1LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RD0LC_0RE0RD_1RF0LG_0LG1RD_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5786_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0LF1LF_0RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0RF1RF_0LF0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_05 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1LE_1LE---_0LE1RA_1LF1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1RE_1RE---_0RE1LA_1RF1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_06 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1LE1RC_0RD0LF_0LE0LB_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1RE1LC_0LD0RF_0RE0RB_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RD_0LE0RC_1RC1LF_1LB0LF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LD_0RE0LC_1LC1RF_1RB0RF_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1LF_0LE1LA_0LF1RC_1LE0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1RF_0RE1RA_0RF1LC_1RE0RG_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_09 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LG_0RE1LF_1LD1RE_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RG_0LE1RF_1RD1LE_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0RF0LC_0RF0RA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0LE_0LF0RC_0LF0LA_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RC_0LE1LA_1LF1LC_0RB0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LC_0RE1RA_1RF1RC_0LB0RG_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_12 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RC_1LE0RD_0LF1LF_0LC1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LC_1RE0LD_0RF1RF_0RC1RG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_13 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RB_0RE0RG_1LF0LC_0LF0RA_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LB_0LE0LG_1RF0RC_0RF0LA_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_14 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RB_1LA0LF_0LG0LD_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0LD1LD_1RE1LB_1RA0RF_0RG0RD_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5786_15 : ~halts (TM_from_str "1RB---_1LC0LA_0LF0LD_1LE0RE_1LF0RG_1RG1LB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0RF0RD_1RE0LE_1RF0LG_1LG1RB_1LC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_16 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0LD_1LE0RD_1RF0LG_1RB0RF_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RA0RD_1RE0LD_1LF0RG_1LB0LF_0RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_17 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0RD_1RC0RD_1LF0LE_1RC0LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE0LD_1LC0LD_1RF0RE_1LC0RG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_18 : ~halts (TM_from_str "1RB---_1LC0LE_1LG1RD_0LD1RE_0RF0RE_1LD1LB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RG1LD_0RD1LE_0LF0LE_1RD1RB_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_19 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1RC0LG_0RF1LA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1LC0RG_0LF1RA_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5786_20 : ~halts (TM_from_str "1RB---_1LC0RD_0LB1LD_1LE0RF_0RE1LA_1LB0RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RB1RD_1RE0LF_0LE1RA_1RB0LG_1LF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_21 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1RB_0RE0RB_1LF0RG_0LC0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RF1LB_0LE0LB_1RF0LG_0RC0LA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_22 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LC_0RE0RA_1RF1LB_1RG0RD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RC_0LE0LA_1LF1RB_1LG0LD_1LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_23 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0RE1RD_1LF1RA_1RC0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_0LE1LD_1RF1LA_1LC0RE_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5786_24 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1LE1RF_0RF1LD_1RA0RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1RE1LF_0LF1RD_1LA0LG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
