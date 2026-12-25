(* CTL7D_251.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_00 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0RF_1LB1LG_1RF0LD_1RC---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RE_1LD0LF_1RB1RG_1LF0RD_1LC---_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0RF_1RE---_0RF0RG_1LB1RE_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0LF_1LE---_0LF0LG_1RB1LE_0RD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE0RE_1LA1RF_0RC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1LB_1LE0LE_1RA1LF_0LC1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_03 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD0RF_1LE1LA_1RC---_1LC0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD0LF_1RE1RA_1LC---_1RC0LG_1RB0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_04 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1RF_0LE1LD_1RA1LA_1LG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1LF_0RE1RD_1LA1RA_1RG0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_05 : ~halts (TM_from_str "1RB0LC_0LA0RF_1RD1LE_0RB---_1LA0LG_1LG1RF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LF_1LD1RE_0LB---_1RA0RG_1RG1LF_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_06 : ~halts (TM_from_str "1RB0LC_0LA1LE_1RD---_1RE0RA_1LB1LF_0LG0RD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RE_1LD---_1LE0LA_1RB1RF_0RG0LD_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_07 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD1LB_1RE0LF_1RB0RD_1LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RD1RB_1LE0RF_1LB0LD_1RA0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_08 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD0LF_1LA1LD_1RD1RG_---1LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_0RD0RF_1RA1RD_1LD1LG_---1RC_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_09 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LC_1RA1RD_1LF0RF_1RG1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_0RD1RC_1LA1LD_1RF0LF_1LG1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_10 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD0RF_1LE1LA_1RC0RA_1LG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LF_1RD0LF_1RE1RA_1LC0LA_1RG1LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_11 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1LC_1RE1LD_---0RF_1RG0RB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1RC_1LE1RD_---0LF_1LG0LB_0LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0LA_0RE1RG_1LF1RA_0LC---_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0RA_0LE1LG_1RF1LA_0RC---_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_13 : ~halts (TM_from_str "1RB0LC_0LC---_0LD1LC_1LE0LF_1RF1RD_1RA1RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_0RD1RC_1RE0RF_1LF1LD_1LA1LG_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_14 : ~halts (TM_from_str "1RB0LC_0LC---_1LD1LC_1LE0RA_0RF1RG_1RD1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RD1RC_1RE0LA_0LF1LG_1LD1LG_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_15 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0RD_0RE1RG_1LC1RF_1LG0RA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RF0LD_0LE1LG_1RC1LF_1RG0LA_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_16 : ~halts (TM_from_str "1RB0LC_0LC---_1RD1LC_1RE0LA_0RF1RF_1LD0RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1LD1RC_1LE0RA_0LF1LF_1RD0LG_0RB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_17 : ~halts (TM_from_str "1RB0LC_0LC---_1RD1LC_1RE0LA_0RF1RF_1LD0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1LD1RC_1LE0RA_0LF1LF_1RD0LG_1RC0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_18 : ~halts (TM_from_str "1RB0LC_0LC---_1RD1LC_1RE0LA_0RF1RF_1LD0RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1LD1RC_1LE0RA_0LF1LF_1RD0LG_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_19 : ~halts (TM_from_str "1RB0LC_0LC---_1RD1LC_1RG0LE_1LD0RF_0LB0RA_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1LD1RC_1LG0RE_1RD0LF_0RB0LA_0LE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_20 : ~halts (TM_from_str "1RB0LC_0LC0LB_0RD1LD_1LE0RE_0LF0RD_1RC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_0LD1RD_1RE0LE_0RF0LD_1LC0RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_21 : ~halts (TM_from_str "1RB0LC_0LC0LB_1RE1LD_1LB1LG_1RF0RD_1RC1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_1LE1RD_1RB1RG_1LF0LD_1LC1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_22 : ~halts (TM_from_str "1RB0LC_0LC0LB_1RE1LD_1RC1LA_0RF0LA_0RG---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_1LE1RD_1LC1RA_0LF0RA_0LG---_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_251_23 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1LC_---1LE_1RF0LD_0RA0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RA1RC_---1RE_1LF0RD_0LA0LG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_24 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RE1LA_0RE---_1LF0RG_0LC0LA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LE1RA_0LE---_1RF0LG_0RC0RA_1LA1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
