(* CTL7D_3680.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3680) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_00 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD0RE_0RB0LD_1RA0RF_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD0LE_0LB0RD_1LA0LF_0RE1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_01 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RE_0RE1RG_1LB1RB_1RB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LE_0LE1LG_1RB1LB_1LB0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3680_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RG_1LE0RG_0RB1LA_0LB1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LG_1RE0LG_0LB1RA_0RB1LE_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3680_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LC_0LA1LE_1RE0RA_0LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD1RC_0RA1RE_1LE0LA_0RB0RG_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_04 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RA_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LA_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_05 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0LF_1RE---_0LA1RG_1LA0LA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0RF_1LE---_0RA1LG_1RA0RA_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RB_1LE0LC_0RA0LD_1RC---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LB_1RE0RC_0LA0RD_1LC---_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_07 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD1RG_1RE0LD_1LB0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD1LG_1LE0RD_1RB0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3680_08 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_0LE0LD_1RE0RA_0LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_0RE0RD_1LE0LA_0RG0RA_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_09 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD0LC_1LE1RD_1LC1LF_1LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD0RC_1RE1LD_1RC1RF_1RG0RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_10 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD0LA_1LE1RD_1RE0RA_1LA1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD0RA_1RE1LD_1LE0LA_1RA1LC_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1RE0RF_1LA1LA_1LA0LE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1LE0LF_1RA1RA_1RA0RE_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_12 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RC0RD_1LE1RF_0LF1LA_1RD0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LC0LD_1RE1LF_0RF1RA_1LD0LD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_13 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LE1RD_0RB0RF_0RC1LF_1LA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_1RE1LD_0LB0LF_0LC1RF_1RA0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_14 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_1LE---_1LA1LF_1RA1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_1RE---_1RA1RF_1LA1RE_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_15 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LB1RD_1RE0RD_0LB0LE_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1RB1LD_1LE0LD_0RB0RE_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_16 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LG_1RE0RD_0LB0LC_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0RG_1LE0LD_0RB0RC_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_17 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LG_1RE0RD_0LB0LC_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0RG_1LE0LD_0RB0RC_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3680_18 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LF_1LE0LB_1LC0LD_1LA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RF_1RE0RB_1RC0RD_1RA1LB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_19 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RB_1LE---_1LF1LC_0LB1LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LB_1RE---_1RF1RC_0RB1RA_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_20 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_1LE1LC_1RE0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_1RE1RC_1LE0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_21 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RB1LD_1RE0LA_0LC0RB_0RD1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LB1RD_1LE0RA_0RC0LB_0LD1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_22 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1LC0LE_0LA0RF_1LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1RC0RE_0RA0LF_1RE0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_23 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LE0LA_1RF1RB_1RG1RD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_1RE0RA_1LF1LB_1LG1LD_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3680_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0RD_1LA1LB_1RE0RF_0LB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0LD_1RA1RB_1LE0LF_0RB0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
