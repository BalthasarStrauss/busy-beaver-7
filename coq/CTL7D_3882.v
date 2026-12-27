(* CTL7D_3882.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3882) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_00 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LD0RA_0LF1LE_1RF1LA_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RD0LA_0RF1RE_1LF1RA_1RB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_01 : ~halts (TM_from_str "1RB1LD_1RC0LC_1RD1RE_1LA0LB_1RF0RC_0RB0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1LD1LE_1RA0RB_1LF0LC_0LB0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_02 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA0RF_1LB1LE_1LB---_1RG0RC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA0LF_1RB1RE_1RB---_1LG0LC_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RG_1LB1LA_1LF0LF_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LG_1RB1RA_1RF0RF_1RB0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_04 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RA_1RC1LE_1LB0LD_---0LG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LA_1LC1RE_1RB0RD_---0RG_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_0RE0LD_1LF1RB_1LA1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_0LE0RD_1RF1LB_1RA1LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1LF_1RB0LE_1LC0LG_1LD1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1RF_1LB0RE_1RC0RG_1RD1RC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA---_1RF0LE_1LA0LB_1LE0RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA---_1LF0RE_1RA0RB_1RE0LG_1LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RD_0RG0LE_1LA1LF_1LE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0LD_0LG0RE_1RA1RF_1RE1RE_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1RE0LD_1LA0RA_---1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LF_1LE0RD_1RA0LA_---1RG_1LD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_0RF0LA_0RF1RB_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_0LF0RA_0LF1LB_1LA0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RE_0LE1LF_0LA0LF_0RA1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LE_0RE1RF_0RA0RF_0LA1RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_12 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LD0RF_0RC1LE_1LF1LC_1RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RD0LF_0LC1RE_1RF1RC_1LB0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RG_0LA1LA_---0LF_0LB0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LG_0RA1RA_---0RF_0RB0LA_0RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3882_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA0RF_---0LE_1LA1LG_0RC1LE_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RA0LF_---0RE_1RA1RG_0LC1RE_0RC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_15 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LC0LF_1LE1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RC0RF_1RE1LG_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD---_1LA0LG_0RF1RB_1RG0RD_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0LD---_1RA0RG_0LF1LB_1LG0LD_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD1RG_1LA0LC_1RF0RB_1LD---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0LD1LG_1RA0RC_1LF0LB_1RD---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3882_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1LB0RC_1RG0LF_0LD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LA_1RB0LC_1LG0RF_0RD0RE_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_19 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_0RG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_0LG0LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_20 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_0LE0RA_1LC0LG_0LG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_0RE0LA_1RC0RG_0RG1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_21 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1RE_1LE0LA_1LA1RA_0RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD1LE_1RE0RA_1RA1LA_0LG0RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_1LF0LA_1RC---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_1RF0RA_1LC---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_23 : ~halts (TM_from_str "1RB1LE_0LC---_1LC1RD_1LA1RF_1LF0RF_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RC1LD_1RA1LF_1RF0LF_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3882_24 : ~halts (TM_from_str "1RB1LE_0LC1RE_---0RD_0RE1RA_1RF0LG_0LA1LF_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LE_---0LD_0LE1LA_1LF0RG_0RA1RF_1LG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
