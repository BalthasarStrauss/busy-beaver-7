(* CTL7D_5046.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5046) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_00 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0LC_1RE1RG_0LF0LB_0LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0LD0RC_1LE1LG_0RF0RB_0RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RE_0LE0LB_1LG1LF_1LE0RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LE_0RE0RB_1RG1RF_1RE0LB_1RA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_02 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1RE1RA_1LF0LG_0RB0LE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD1LG_1LE1LA_1RF0RG_0LB0RE_0LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_03 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1RE1RA_1LF0LG_0RB0LE_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD1LG_1LE1LA_1RF0RG_0LB0RE_0LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_04 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RG_1LE1LB_1LF0LC_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LG_1RE1RB_1RF0RC_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_05 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LE_1RE0LC_1LC0RF_1RE0RA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RE_1LE0RC_1RC0LF_1LE0LA_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LG_0LE0LD_1RF0LC_1RF0RA_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RG_0RE0RD_1LF0RC_1LF0LA_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_07 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_1RF0LC_1RF0RA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_1LF0RC_1LF0LA_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_08 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LD_1LE1LA_1RF0LD_0RG0RE_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RD_1RE1RA_1LF0RD_0LG0LE_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5046_09 : ~halts (TM_from_str "1RB---_1LC0LA_0RF0LD_0LE1LD_1RC1LB_1RG0RD_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LF0RD_0RE1RD_1LC1RB_1LG0LD_0RC1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5046_10 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LF0RE_0RF1RD_0LG0RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_0RF0LE_0LF1LD_0RG0LA_0LD0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0LB0RA_1LE1RF_1RC1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_0RB0LA_1RE1LF_1LC1LG_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0LB0RA_1LE1RF_1RC1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_0RB0LA_1RE1LF_1LC1LG_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_13 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1RC_1LA1LE_0LF0LD_0LG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD1LC_1RA1RE_0RF0RD_0RG0LA_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RE1RD_1LF1RC_1LD0RA_0LG1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE1LD_1RF1LC_1RD0LA_0RG1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_15 : ~halts (TM_from_str "1RB---_1LC0RA_1LE1RD_1RG1RC_1LF0LF_1RB0LE_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE1LD_1LG1LC_1RF0RF_1LB0RE_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_16 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1LC_1RF0LC_1RG0RE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC1RC_1LF0RC_1LG0LE_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_17 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1LG1RA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1RG1LA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_18 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG1RA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG1LA_1LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_19 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG1RA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG1LA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_20 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_1RC1LD_1LF0RF_1LA1LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LB_1LC1RD_1RF0LF_1RA1RG_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_21 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1RD_0RA1RE_0LF0RF_1LG0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF1LD_0LA1LE_0RF0LF_1RG0LB_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_22 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_0LE0RA_1LF1RG_1RG1RD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_0RE0LA_1RF1LG_1LG1LD_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0LD_1LE1LG_0RF0LG_0RB1RD_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RA0RD_1RE1RG_0LF0RG_0LB1LD_0RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5046_24 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_0LE1RE_1LB1LE_1RB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_0RE1LE_1RB1RE_1LB0LG_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
