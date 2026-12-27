(* CTL7D_5971.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5971) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_00 : ~halts (TM_from_str "1RB1RC_0RC1LD_0RD1RA_1LD0LE_0LF0LG_1LB---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_0LD1LA_1RD0RE_0RF0RG_1RB---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_01 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0RB_0LE0RA_1LF1RB_0LG---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_1RD0LB_0RE0LA_1RF1LB_0RG---_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_02 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LD0RA_1LF0LE_1LC0RG_0RE---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1RD0LA_1RF0RE_1RC0LG_0LE---_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_03 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD1LD_0RB0RA_1LF1RA_1LG---_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD1RD_0LB0LA_1RF1LA_1RG---_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_04 : ~halts (TM_from_str "1RB1RC_1LC1LB_0RE0LD_1LB1LE_1LD0RF_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_0LE0RD_1RB1RE_1RD0LF_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_05 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_1RE0LD_1LF1RG_---0RC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_1LE0RD_1RF1LG_---0LC_0LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_06 : ~halts (TM_from_str "1RB1RD_0LC0RG_---1LD_1LE0RA_1LF0LD_0RB1LB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_---1RD_1RE0LA_1RF0RD_0LB1RB_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LD0LB_0RE1LG_1RA0RF_1RD---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0RD0RB_0LE1RG_1LA0LF_1LD---_1LG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RB1LD_1RA0LE_0RA1LF_1LF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LB1RD_1LA0RE_0LA1RF_1RF1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5971_09 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0RA_0LE1RB_1LF1RF_1LG0LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0LD0LA_0RE1LB_1RF1LF_1RG0RF_1LC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_10 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_0RE1LC_0RF0LD_1RA1RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG1RD_0LE1RC_0LF0RD_1LA1LE_1LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_11 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LG1LD_1LE---_1LF0RA_1LB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RG1RD_1RE---_1RF0LA_1RB0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_12 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RA0LD_0RE1LD_1LF1RC_1LD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LA0RD_0LE1RD_1RF1LC_1RD0LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5971_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0RE1LF_---0RA_1RG0LB_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0LE1RF_---0LA_1LG0RB_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_14 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LD1RB_0LG1LE_0RA0LE_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RD1LB_0RG1RE_0LA0RE_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_15 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD1LB_0LE---_0RF0LB_0RG1RA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RD1RB_0RE---_0LF0RB_0LG1LA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_16 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD1LD_1LE0LD_0RF1RG_---0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD1RD_1RE0RD_0LF1LG_---0LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_17 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_---1RE_0RA0RC_1RG0RD_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_---1LE_0LA0LC_1LG0LD_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5971_18 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD0RE_1LB0LF_1LD1RC_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD0LE_1RB0RF_1RD1LC_1RD1LG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_19 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD0RC_1LE1RA_0LD1LF_0RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LC_1RD0LC_1RE1LA_0RD1RF_0LA0RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE1RA_1LF0LB_0RD0LF_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE1LA_1RF0RB_0LD0RF_1RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LF1LD_1RD1LE_---0LC_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RF1RD_1LD1RE_---0RC_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5971_22 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LB_1LE0LD_0RB1LD_1RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1RB_1RE0RD_0LB1RD_1LA1LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
