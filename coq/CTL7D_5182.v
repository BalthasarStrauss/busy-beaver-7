(* CTL7D_5182.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5182) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB1LA_1LA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB1RA_1RA1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RG_1LB0LE_0RF0LA_1RD---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1LD0LG_1RB0RE_0LF0RA_1LD---_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RB_1LE0LF_0LA1LE_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0LD0LB_1RE0RF_0RA1RE_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_---1LE_0RE0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LF_---1RE_0LE0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RE_0LB0LA_0RE1RF_0RG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LE_0RB0RA_0LE1LF_0LG---_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5182_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LC1LC_0RA0LC_0LD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LF_0RC1RC_0LA0RC_0RD0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RA_1LF0LE_0RD1RE_0LA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD0LA_1RF0RE_0LD1LE_0RA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_07 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LC0RD_1LE1RB_1LF1RA_1LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RC0LD_1RE1LB_1RF1LA_1RA1RF_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_08 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RF1RD_1LA---_0LC0LF_0RG0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1LF1LD_1RA---_0RC0RF_0LG0LA_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5182_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1LG_1LA---_1LF0RE_0LC0RA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1RG_1RA---_1RF0LE_0RC0LA_0LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD1RC_1LE0RA_1LF1LE_1LA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD1LC_1RE0LA_1RF1RE_1RA0RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1LF_0LA1LD_1LB0RG_1RE---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD1RF_0RA1RD_1RB0LG_1LE---_1RC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_12 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA1RG_1LF0LC_0LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1LB1LD_1RA1LG_1RF0RC_0RC0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RB1LE_1RF1LB_0RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_---1RA_1LB1RE_1LF1RB_0LG0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RG1LA_1RB1LE_1RF1LB_0RF0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0LG1RA_1LB1RE_1LF1RB_0LF0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_15 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD0LF_1RG0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD0RF_1LG0LD_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_16 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA1LA_0LC1LG_0LD1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1RD_0LA1RA_0RC1RG_0RD1RC_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_17 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_0RD0RB_0LF0LG_0RA---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RC1RA_0LD0LB_0RF0RG_0LA---_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5182_18 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD1LD_1RA0LB_0RA1LA_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LD1RD_1LA0RB_0LA1RA_1LG1LE_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1LE0RF_1LA0LD_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1RE0LF_1RA0RD_1LD1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RB_1RF0LA_1LD1LA_0RB1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LB_1LF0RA_1RD1RA_0LB1LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_21 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RG_1RE0LA_1LF0RA_1RA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1LG_1LE0RA_1RF0LA_1LA1RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5182_22 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD0RB_1RE0LA_1LF1LG_1LD0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD0LB_1LE0RA_1RF1RG_1RD0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_23 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RD_1RB---_1RF1RB_1LA0LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LD_1LB---_1LF1LB_1RA0RG_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5182_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LG0RD_---1RE_1LA1RA_1LC1LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RG0LD_---1LE_1RA1LA_1RC1RE_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
