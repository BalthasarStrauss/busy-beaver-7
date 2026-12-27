(* CTL7D_4844.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4844) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_00 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1LA1RC_0RF1RF_1LB0RG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD0RB_1RA1LC_0LF1LF_1RB0LG_0RE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_01 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LC_1LE1LD_1RF0RF_1LE1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RC_1RE1RD_1LF0LF_1RE1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4844_02 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0RD_0RB1RE_1LF1RB_0LG0LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0LD_0LB1LE_1RF1LB_0RG0RF_1LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_03 : ~halts (TM_from_str "1RB---_1LC1RB_0RG0RD_1LE1RD_0LC1LF_1RG0LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LG0LD_1RE1LD_0RC1RF_1LG0RE_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_04 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0LB_0RE0LC_0LG1RF_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0RB_0LE0RC_0RG1LF_1LG0LC_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_05 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_0LG1RE_0RB0LD_1LE0LC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF0LD_0RG1LE_0LB0RD_1RE0RC_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4844_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE0LG_0LF1RF_1RE0RA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LE0RG_0RF1LF_1LE0LA_1LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1RC_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD1LC_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1LB0RD_0RG1RB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1RB0LD_0LG1LB_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_09 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LB_0RE0LE_1RA1RB_0RD0LG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RB_0LE0RE_1LA1LB_0LD0RG_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0LB0LC_1RF1LE_0RB1RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RE0RD_0RB0RC_1LF1RE_0LB1LF_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1RE0LC_0LF0RD_1LD1RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1LE0RC_0RF0LD_1RD1LA_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LB_1RA0RE_0RF1RD_1LF1RE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RB_1LA0LE_0LF1LD_1RF1LE_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_1RB0LE_0LF1LD_0LB0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_1LB0RE_0RF1RD_0RB0RF_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1RE0RB_1LB0LF_1RE1LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_1LE0LB_1RB0RF_1LE1RE_0RG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_15 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1LC1RF_1RA0LC_0RG0RE_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RE_1RC1LF_1LA0RC_0LG0LE_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4844_16 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_0RE0RA_1LF1RC_0RG0LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_0LE0LA_1RF1LC_0LG0RG_1RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_17 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RB_1RE0RE_1RF0RA_1LG0RD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LB_1LE0LE_1LF0LA_1RG0LD_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RG0LE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LG0RE_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_19 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0RG_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG1RC_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG1LC_0RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_21 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1LE0LE_1RA1LF_1LG1RD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1RE0RE_1LA1RF_1RG1LD_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_22 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_0LE1LE_1RF0LD_1RA0LE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LG_0RE1RE_1LF0RD_1LA0RE_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_23 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LF_1LE0LC_1RA1LC_1RG0LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RF_1RE0RC_1LA1RC_1LG0RC_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4844_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_1LG1LE_0RE1LA_1RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_1RG1RE_0LE1RA_1LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
