(* CTL7D_2135.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2135) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_00 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LC1RD_1LE1RA_---1LF_1LA0LB_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RC1LD_1RE1LA_---1RF_1RA0RB_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2135_01 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD1RE_1LE0RB_0RF0LC_---1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD1LE_1RE0LB_0LF0RC_---1LA_1RE0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RF_1LA0LE_1LC1LD_1RA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LF_1RA0RE_1RC1RD_1LA1LB_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_03 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RG1LD_1RE1LE_0LF0LD_0RC1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LG1RD_1LE1RE_0RF0RD_0LC1RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_04 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LC0LA_0LE1LB_1RE0RF_1RG---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RC0RA_0RE1RB_1LE0LF_1LG---_0RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_05 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1LE0RD_1RF0LD_1LA0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1RE0LD_1LF0RD_1RA0LE_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2135_06 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LC1LD_0RA0LE_---0LF_0RA0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RC1RD_0LA0RE_---0RF_0LA0RG_0RF1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2135_07 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LC1LD_0RA1LE_---0RF_0RA0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RC1RD_0LA1RE_---0LF_0LA0RG_0RF1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_08 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RE_1LE1RG_0RA0RF_1RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD1LE_1RE1LG_0LA0LF_1LA0RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_09 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_10 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LD1LD_1RE0LF_0RD1RA_0LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_0RD1RD_1LE0RF_0LD1LA_0RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_11 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RD1LB_---1RA_1LB0RF_1RG1RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0LD1RB_---1LA_1RB0LF_1LG1LD_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LD1LB_1LE1LF_1RA1LE_---0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RD1RB_1RE1RF_1LA1RE_---0RG_0RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF0LD_1LE0LG_0RE0LB_1LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF0RD_1RE0RG_0LE0RB_1RD0LA_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1RA0LC_0RF1RG_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1LA0RC_0LF1LG_1RG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1RA0LC_1RF1RG_0LE0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1LA0RC_1LF1LG_0RE0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF0RG_0LE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF0LG_0RE0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0RB0LC_0LF1RB_1RE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0LB0RC_0RF1LB_1LE1LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_18 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LD0LB_1RE---_0LB1LF_0LG0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RD0RB_1LE---_0RB1RF_0RG0LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_19 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1RA0LB_0RG---_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1LA0RB_0LG---_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2135_20 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_1LA0RE_0LC---_0RG0RF_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_1RA0LE_0RC---_0LG0LF_0LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_21 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2135_22 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LF_0RA0LE_0RF1LE_1LG1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RF_0LA0RE_0LF1RE_1RG1RC_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2135_23 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD0RF_0RA0LE_1LC1LF_0LG0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD0LF_0LA0RE_1RC1RF_0RG0LF_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2135_24 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LB_---0LE_1RA0LF_1LE1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RB_---0RE_1LA0RF_1RE1RG_0RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
