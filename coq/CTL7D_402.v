(* CTL7D_402.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 402) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_402_00 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE0LG_0LA1LA_0LD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE0RG_0RA1RA_0RD1RF_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_01 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE0LG_0RC1LA_0LD1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE0RG_0LC1RA_0RD1RF_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RB_0LE0RF_---1LC_0LG1RC_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LB_0RE0LF_---1RC_0RG1LC_0LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_1LE0RB_0LB1LC_1LG0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1RC_1RE0LB_0RB1RC_1RG0RD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_04 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_1LE0RB_0LB1RC_1LG0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1RC_1RE0LB_0RB1LC_1RG0RD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LB0RD_1RE1LD_1LA1LG_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RB0LD_1LE1RD_1RA1RG_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LB1RD_1RE0LD_1LA0RG_1LB1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RB1LD_1LE0RD_1RA0LG_1RB1RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0LE_0LC0LA_1RF1LE_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0RE_0RC0RA_1LF1RE_1LA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_08 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RG_0LE---_1RF0LB_1RA0RE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LG_0RE---_1LF0RB_1LA0LE_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RG_0LE---_1RF0LB_1RA0RE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LG_0RE---_1LF0RB_1LA0LE_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RA_0RE0LG_---1LF_1LA1LG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LA_0LE0RG_---1RF_1RA1RG_1LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD0RG_1LE0RA_0LA1LE_1LD0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD0LG_1RE0LA_0RA1RE_1RD0LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD1LG_1RE0LD_1LA0RG_1LB1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD1RG_1LE0RD_1RA0LG_1RB1RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_13 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD---_1LA1LD_1RD0RG_0LA0RE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD---_1RA1RD_1LD0LG_0RA0LE_0RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_14 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LC1LD_0RB0LG_---1RA_0LA1LF_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RC1RD_0LB0RG_---1LA_0RA1RF_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_15 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD---_0LD1LA_1LD0RF_1RG1LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD---_0RD1RA_1RD0LF_1LG1RF_0LB0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_16 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD---_0LE0LG_0RA1RF_1LD0LB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD---_0RE0RG_0LA1LF_1RD0RB_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_402_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RF_1LE---_1RA0RB_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LF_1RE---_1LA0LB_1RA1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_402_18 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LE---_1RA0RB_1LA0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RE---_1LA0LB_1RA0RG_1RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_402_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LE---_1RA0RB_1LF0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RE---_1LA0LB_1RF0RG_1RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_20 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_1RE1RG_0LA0RG_0LB1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD---_1LE1LG_0RA0LG_0RB1RF_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_21 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LA_1LB0RD_1RG1LA_0LE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RA_1RB0LD_1LG1RA_0RE0RF_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_22 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LE_1LC1RA_1RA---_1RD0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RE_1RC1LA_1LA---_1LD0RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_23 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RF_1LB0RD_1RG1LA_0LE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LF_1RB0LD_1LG1RA_0RE0RF_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_402_24 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD0LF_1LD0LE_1RA0RA_0RG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD0RF_1RD0RE_1LA0LA_0LG0RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
