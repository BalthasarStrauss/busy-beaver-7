(* CTL7D_3181.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3181) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3181_00 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LD_0LE0RA_1RF1LD_1LG0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RD_0RE0LA_1LF1RD_1RG0RC_1LB0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_01 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_1LE0LC_1RF0LD_0LG0RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RF_1RE0RC_1LF0RD_0RG0LA_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_02 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RA_1RE0RD_1LF0LE_0LG0LE_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LA_1LE0LD_1RF0RE_0RG0RE_0LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_03 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1RE0LD_1LF1RG_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1LE0RD_1RF1LG_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_04 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RA_1RG0LE_1LD0LF_1LE1LE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LA_1LG0RE_1RD0RF_1RE1RE_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_05 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RA_1RG0LE_1LD0LF_1RF1LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LA_1LG0RE_1RD0RF_1LF1RE_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_0RA0LD_0LD1LE_1RG1RF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RE_0LA0RD_0RD1RE_1LG1LF_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RC_1RE0RG_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LC_1LE0LG_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_09 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_10 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RE_1LF1LC_1RG0LC_1LE1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LE_1RF1RC_1LG0RC_1RE1RA_0LF0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_11 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_1LB1RB_0LC0LE_1RA0RG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LF_1RB1LB_0RC0RE_1LA0LG_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_0LD0RE_1RF1LG_1LD0LB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RG_0RD0LE_1LF1RG_1RD0RB_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_13 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1RF0LE_1RB0LD_0LG1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1LF0RE_1LB0RD_0RG1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_14 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RB_1LE0LG_1LG1LC_1RA1LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0LB_1RE0RG_1RG1RC_1LA1RE_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3181_15 : ~halts (TM_from_str "1RB0LA_0LC0RE_---1LD_1RB1LF_1RA0RG_1LE1LB_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_---1RD_1LB1RF_1LA0LG_1RE1RB_0LE1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_16 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LD_0RE0LG_1LF1RA_1LG1LB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0RD_0LE0RG_1RF1LA_1RG1RB_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_17 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LC1RD_0LG1RE_1RF1LF_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RC1LD_0RG1LE_1LF1RF_1LG0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_18 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1LB_1LB1RC_---1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1RB_1RB1LC_---1LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_19 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD0RD_1RE1LF_0RG1LD_0LD1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD0LD_1LE1RF_0LG1RD_0RD1RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3181_20 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0LD_1RE---_1RF1RC_0RF0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0RD_1LE---_1LF1LC_0LF0LB_0RC1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_21 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1RE1LG_1LA0RF_1RG1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1LE1RG_1RA0LF_1LG1LE_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RD0LD_1RA0LC_0RF1LD_0LC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LD0RD_1LA0RC_0LF1RD_0RC0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3181_23 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_1LB0RE_1RB1RF_1RE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_1RB0LE_1LB1LF_1LE0LG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3181_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_0LE1LF_0LD0RA_1RG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_0RE1RF_0RD0LA_1LG0RF_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
