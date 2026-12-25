(* CTL7D_998.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 998) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_00 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RG1LD_0LE1LC_0RA1LA_1RA0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1LG1RD_0RE1RC_0LA1RA_1LA0LC_---0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_01 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LD1LC_0RE0LF_---1RA_1RD0RB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RD1RC_0LE0RF_---1LA_1LD0LB_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_02 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0LC_1RE0LG_1RF0LE_1RG0RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0RD0RC_1LE0RG_1LF0RE_1LG0LB_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_03 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LE_1RE1RG_1LF1RB_0RG0LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RE_1LE1LG_1RF1LB_0LG0RE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_04 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RF_1LE0RG_0LA0LD_1LG1RB_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LF_1RE0LG_0RA0RD_1RG1LB_0RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_998_05 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RD_0RE0LG_1RF1LB_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LD_0LE0RG_1LF1RB_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_998_06 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RF_0RE0LG_1LB1RD_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LF_0LE0RG_1RB1LD_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_1LE0LF_0LA1LE_0LG0RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LE_1RE0RF_0RA1RE_0RG0LG_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LA_1RA0LD_0RG0RE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RA_1LA0RD_0LG0LE_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_09 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LD_0LE0RG_0LA1LF_1LD0LB_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RD_0RE0LG_0RA1RF_1RD0RB_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_10 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RA_0LE0RF_0LA1LE_0LA0RG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LA_0RE0LF_0RA1RE_0RA0LG_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_11 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RE_0LE0LA_1RC0RF_1LD0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LE_0RE0RA_1LC0LF_1RD0LG_1LA0RB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_12 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RD_1RE1LA_---0RF_1RB1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LD_1LE1RA_---0LF_1LB1LG_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_13 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RD_1RE1LA_---0RF_1RB1RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LD_1LE1RA_---0LF_1LB1LG_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_14 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RE_1LE0RD_0RF0LG_---1RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LE_1RE0LD_0LF0RG_---1LG_1RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_15 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1RD1RE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1LD1LE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_16 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RF_1LE1LG_0LA0LD_0RB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LF_1RE1RG_0RA0RD_0LB0LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_998_17 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_998_18 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_1RG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_1LG1LC_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_998_19 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_1RG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_1LG1LC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_20 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD0RA_1RE---_1LF1RC_1RE1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD0LA_1LE---_1RF1LC_1LE1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_21 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1LG_1RE1LF_1LD0RA_0LC0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD1RG_1LE1RF_1RD0LA_0RC0RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_22 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA0LD_0LE0RE_1RF0LF_1RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA0RD_0RE0LE_1LF0RF_1LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_23 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD0RE_1LE0LF_0LA1LE_1LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RD0LE_1RE0RF_0RA1RE_1RG0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_998_24 : ~halts (TM_from_str "1RB1LD_0RC0LE_0LD1RF_1LA1LC_1LB1LE_1RG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0RD1LF_1RA1RC_1RB1RE_1LG0LA_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
