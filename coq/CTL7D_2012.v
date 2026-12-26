(* CTL7D_2012.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2012) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2012_00 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RD1LB_1RE0LD_0RA0RF_1RA0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LD1RB_1LE0RD_0LA0LF_1LA0LD_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2012_01 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RA0LD_1LE1RD_1RF0LB_0RC1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LA0RD_1RE1LD_1LF0RB_0LC1LE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RF_0RG1LA_0LD1LB_1RC0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LF_0LG1RA_0RD1RB_1LC0LC_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2012_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0RE_1LE1LD_1LF0LD_0RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0LE_1RE1RD_1RF0RD_0LG0RB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD---_0RE0RE_1RF0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_05 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0LC_1RG0LE_1RE1LF_0RC1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0RC_1LG0RE_1LE1RF_0LC1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RD_0RF1LC_1RG0LC_---0RE_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LD_0LF1RC_1LG0RC_---0LE_1LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LA_1LE0LB_1LC0LG_0RD1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RA_1RE0RB_1RC0RG_0LD1LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2012_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_1LE1LD_1RC0LG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LB_1RE1RD_1LC0RG_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD1RF_1LE0LA_1LA0LC_1RE0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD1LF_1RE0RA_1RA0RC_1LE0LE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2012_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1RE0LD_1LA1LF_---1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD1RC_1LE0RD_1RA1RF_---1LG_0LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2012_11 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LA0RF_1RD1LE_1LB0LA_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RA0LF_1LD1RE_1RB0RA_1LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2012_12 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RG_1RF0LE_0LB1LB_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LG_1LF0RE_0RB1RB_0LA0LD_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_13 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1RE_1LA0LA_0RG1RF_0RA1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1LD1LE_1RA0RA_0LG1LF_0LA1RC_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_14 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LB_0LF0LA_---0LF_0LG0LB_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1RB_0RF0RA_---0RF_0RG0RB_1LG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_15 : ~halts (TM_from_str "1RB1LD_1RC1RA_0RD0RE_1LB0LF_1RD---_0LC1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0LD0LE_1RB0RF_1LD---_0RC1RG_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LF1LE_1LD0LG_1RE---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RF1RE_1RD0RG_1LE---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1RG1LE_1LC0LF_0RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1LG1RE_1RC0RF_0LG0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_---0RE_1RA0LF_1LG0RE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_---0LE_1LA0RF_1RG0LE_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_1RA0LE_1LC0LG_1LF1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_1LA0RE_1RC0RG_1RF1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_20 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RC0RD_1RE1RF_1LB0LG_---1RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LC0LD_1LE1LF_1RB0RG_---1LG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2012_21 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_0RB0RE_0RG1LF_0LA0LF_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RC1LD_0LB0LE_0LG1RF_0RA0RF_1LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_22 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LA0RG_1LC1LA_1LE0LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1RA0LG_1RC1RA_1RE0RG_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LF_1LA0RE_0LA0RG_1LF0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RF_1RA0LE_0RA0LG_1RF0RB_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2012_24 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0LF_0LB1LG_0RF0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0RF_0RB1RG_0LF0RB_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
