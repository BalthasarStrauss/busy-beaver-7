(* CTL7D_765.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 765) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LE_1RE0LE_1LF1LA_1LC0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RE_1LE0RE_1RF1RA_1RC0RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_01 : ~halts (TM_from_str "1RB0RG_0RC1RB_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_0LE---_0RA0LF_1LE0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_0RE---_0LA0RF_1RE0RG_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_03 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE0LC_1LF1LD_1RG1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE0RC_1RF1RD_1LG1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_04 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RD_0LE---_0RF0LB_1LG0LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LD_0RE---_0LF0RB_1RG0RF_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RF_0LE---_0LF0LB_1LG0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LF_0RE---_0RF0RB_1RG0LD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_06 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_07 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_08 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LG0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_09 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD1RF_1RB0LE_1RA0LD_0LF0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD1LF_1LB0RE_1LA0RD_0RF0RA_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_10 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD1RG_0LE---_1LF0LE_1LG0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD1LG_0RE---_1RF0RE_1RG0RE_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_765_11 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD---_1LE0LF_1RG1LF_1RA1LD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD---_1RE0RF_1LG1RF_1LA1RD_1RE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_12 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD0RE_1RE---_1LF0LF_1RA0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD0LE_1LE---_1RF0RF_1LA0RE_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_13 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD0RE_1RE---_1LF0LF_1RA0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD0LE_1LE---_1RF0RF_1LA0RE_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_14 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD0RA_1LE0LC_1RF1LD_1LG1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD0LA_1RE0RC_1LF1RD_1RG1LF_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_15 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_0LE0LD_1LB0LC_0RA1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_0RE0RD_1RB0RC_0LA1LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_16 : ~halts (TM_from_str "1RB0RG_0RC1RD_1RD---_1RE0RA_1LF0LE_0LB1LF_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1LD---_1LE0LA_1RF0RE_0RB1RF_0LF0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_765_17 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0LD_1LE1LC_1RG0RF_---1RC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD0RD_1RE1RC_1LG0LF_---1LC_1RF1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_765_18 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RA_1LE---_0RB0LF_1LA0LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LA_1RE---_0LB0RF_1RA0RG_1LD0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_19 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RD_1LE0LF_1LF0RF_1RA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LD_1RE0RF_1RF0LF_1LA1RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_20 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RD_1LE1LF_1RF1LD_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LD_1RE1RF_1LF1RD_1LA0RF_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_765_21 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RE_1LB0LD_1RA0LF_---1RC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LE_1RB0RD_1LA0RF_---1LC_1LA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_765_22 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LD_1LC0LE_0LG0RF_1RA---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0RD_1RC0RE_0RG0LF_1LA---_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_23 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD1RA_1LE0LE_1LA1LD_1RC0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD1LA_1RE0RE_1RA1RD_1LC0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_765_24 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1LE0LE_1RB0LD_1LA0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD---_1RE0RE_1LB0RD_1RA0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
