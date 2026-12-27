(* CTL7D_5285.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5285) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD1RF_0LE0RD_1LF0RC_1RA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD1LF_0RE0LD_1RF0LC_1LA0RD_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_01 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RE0LD_1LB0LD_1RB1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0LE0RD_1RB0RD_1LB1LF_1RA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_02 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RE0LD_1LB1LG_1RB1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0LE0RD_1RB1RG_1LB1LF_1RA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE1LD_1LC0LC_0RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE1RD_1RC0RC_0LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE1LD_1LC0LC_0RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE1RD_1RC0RC_0LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RA_0LE0LE_1LE1LF_1LA0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LA_0RE0RE_1RE1RF_1RA0RA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_06 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0LD_0LE1LC_1RF1LB_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1RE0RD_0RE1RC_1LF1RB_1LC1LG_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF1LD_0RA0LE_1LD1LC_---0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LF1RD_0LA0RE_1RD1RC_---0LG_0RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_08 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0RA_1LE1LD_1RC0LF_0LD1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LD0LA_1RE1RD_1LC0RF_0RD1RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_09 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RG_0LE---_1LF1LE_0LG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1LG_0RE---_1RF1RE_0RG0RA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_0RD---_1LD0LE_1LA0LF_1RB0LG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0LD---_1RD0RE_1RA0RF_1LB0RG_1LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_11 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA1LB_1RE1LD_0LG0RF_---0RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA1RB_1LE1RD_0RG0LF_---0LA_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0LG_0RA1RF_0RE0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0RG_0LA1LF_0LE0RA_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LG_0RE1LE_1RA1RF_1RG0LC_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RG_0LE1RE_1LA1LF_1LG0RC_1RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RG_0LF0LE_1RD1LD_1RB0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0LG_0RF0RE_1LD1RD_1LB0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_15 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1LE_0RA0LC_1RF1LD_---0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1RE_0LA0RC_1LF1RD_---0LG_1RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_16 : ~halts (TM_from_str "1RB1RE_0LC---_1RA1LD_1RE1LF_1RG0RC_1LC1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LA1RD_1LE1RF_1LG0LC_1RC1RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_17 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LE0LD_0RC1LF_1RA1LB_0LA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RE0RD_0LC1RF_1LA1RB_0RA1RD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_18 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RA0LD_1LB0LD_0LG1RF_0RC---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LA0RD_1RB0RD_0RG1LF_0LC---_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_19 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_0RC1RF_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_0LC1LF_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5285_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE0LG_1LF1RE_1RD0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE0RG_1RF1LE_1LD0RB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_21 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RD0LD_1LA1LF_1RF0RD_1LC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LD0RD_1RA1RF_1LF0LD_1RC1LG_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LG_0RG1RF_0RC---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RG_0LG1LF_0LC---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_1RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5285_24 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LG_0RD1LF_0RC1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RG_0LD1RF_0LC1LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
