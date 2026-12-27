(* CTL7D_4893.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4893) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RA0RD_1LE1RD_0LC1LF_1RG0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LA0LD_1RE1LD_0RC1RF_1LG0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4893_01 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1LD_0LE0RF_1LC0LB_1LE0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1RD_0RE0LF_1RC0RB_1RE0LG_1LF1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4893_02 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RB_1LE1RE_0RG1RC_0LG0LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF0LB_1RE1LE_0LG1LC_0RG0RC_0RA1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_03 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LC1LE_1RF0RC_1RG1RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_1RC1RE_1LF0LC_1LG1LE_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB0LG_1RA0RF_0RD1RE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB0RG_1LA0LF_0LD1LE_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_05 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_1RE0LC_0LF0RD_1LD1RA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_1LE0RC_0RF0LD_1RD1LA_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_06 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RC_1RE1RC_1LE0LF_1LG1LA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LC_1LE1LC_1RE0RF_1RG1RA_0RB0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_07 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RA_1LE0LE_1RG0LF_0RD0LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LA_1RE0RE_1LG0RF_0LD0RD_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_08 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LC_1RE0RG_1LF1RC_0RA1LB_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RC_1LE0LG_1RF1LC_0LA1RB_0RF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1LA1LE_0LF0LE_1LB0RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_1RA1RE_0RF0RE_1RB0LC_0LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_10 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0LF_1LB1RF_1LG0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE0RF_1RB1LF_1RG0LB_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_0LF0LC_1RG0LD_0RE0RC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_0RF0RC_1LG0RD_0LE0LC_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_12 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1RE0RF_1LB0LF_1RG1LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1LE0LF_1RB0RF_1LG1RE_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1RE0RB_1LB0LF_1RE1LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_1LE0LB_1RB0RF_1LE1RE_0RA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RB_1LB0RG_0LA0LF_1LD1LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LB_1RB0LG_0RA0RF_1RD1RE_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_15 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RC_1LA1LE_0LF0LD_0LG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LC_1RA1RE_0RF0RD_0RG0LA_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RA0LE_1LF0RE_0LD0LC_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LA0RE_1RF0LE_0RD0RC_0RG0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_17 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RA0LE_1LF0RE_0LD0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LA0RE_1RF0LE_0RD0RC_1LB1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_18 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RB_1RE0RA_0LF0LE_1LB0RG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LB_1LE0LA_0RF0RE_1RB0LG_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_19 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_0RE0LF_1LG0LE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_0LE0RF_1RG0RE_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG0RF_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG0LF_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_21 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1RE0LD_1LF0RC_0LG0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1LE0RD_1RF0LC_0RG0RF_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_22 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RC_0RE0LE_1RF0LF_1LE0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LC_0LE0RE_1LF0RF_1RE0RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_23 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE0LF_1LF0LF_0LG0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE0RF_1RF0RF_0RG0RE_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4893_24 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1LD0LE_1RA1LF_1LG1RD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1RD0RE_1LA1RF_1RG1LD_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
