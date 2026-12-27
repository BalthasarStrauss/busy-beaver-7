(* CTL7D_2423.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2423) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_00 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_0LE1LD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_0RE1RD_1RF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_01 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RE1LD_1LC0LC_0RG1RF_0RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LE1RD_1RC0RC_0LG1LF_0LA1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0LC_1RD0RA_---1RF_1LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0RC_1LD0LA_---1LF_1RG1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD1LB_0RA0RE_1RD0RA_1LA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD1RB_0LA0LE_1LD0LA_1RA0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1LA0LG_1LF0LC_1RC0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---1RD_1RA0RG_1RF0RC_1LC0RG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0RB0LF_1RB0RF_1RG0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0LB0RF_1LB0LF_1LG0RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LB_0RA0LG_1LB0RC_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RB_0LA0RG_1RB0LC_1LA0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_08 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_1RE1RG_0RF0LC_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_1LE1LG_0LF0RC_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_09 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD0RA_0RG1RF_1RA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD0LA_0LG1LF_1LA0RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2423_10 : ~halts (TM_from_str "1RB1RE_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1RD0RE_1RA0LF_1LF0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1LD0LE_1LA0RF_1RF0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RC_1LF0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LC_1RF0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_1LB1LA_1RG0RD_0LF0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_1RB1RA_1LG0LD_0RF0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LE0LD_1LC0LE_1LF1LC_1RB0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RE0RD_1RC0RE_1RF1RC_1LB0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2423_15 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_1RF0RE_0RC1RE_0RA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD1RB_1LF0LE_0LC1LE_0LA0LF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_16 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1RF_1LE0LB_0RA1RE_0LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1LF_1RE0RB_0LA1LE_0RG---_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2423_17 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RF_1LD0RA_1LB0LE_0RC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD0LF_1RD0LA_1RB0RE_0LC0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2423_18 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RF_1LD0RA_1LB0LE_0RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD0LF_1RD0LA_1RB0RE_0LC0LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2423_19 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD0LC_0LE1LA_1RF1LC_1RD0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RD0RC_0RE1RA_1LF1RC_1LD0LB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2423_20 : ~halts (TM_from_str "1RB1RF_0LC1LF_1RD0LD_1LE1LD_1RB0LA_0RC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_1LD0RD_1RE1RD_1LB0RA_0LC1LG_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_21 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_22 : ~halts (TM_from_str "1RB1RF_0RC1LD_0RD0LG_1LD0RE_---1RA_1RB1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_0LD0RG_1RD0LE_---1LA_1LB1RG_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_23 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LD_1RE1LD_1RA0RB_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_1LD0RD_1LE1RD_1LA0LB_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2423_24 : ~halts (TM_from_str "1RB1RF_1LC---_1RD1LC_0RF0LE_0LC1LE_1RG0LC_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LD1RC_0LF0RE_0RC1RE_1LG0RC_0RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
