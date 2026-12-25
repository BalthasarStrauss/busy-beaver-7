(* CTL7D_813.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 813) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RE_1LF0LC_0LD---_1RA0RD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LE_1RF0RC_0RD---_1LA0LD_0RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RF_1RF1LE_1RB0LE_0RA1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LF_1LF1RE_1LB0RE_0LA1LE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_02 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1LE_0LE1LD_1RA0LF_---1LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1RE_0RE1RD_1LA0RF_---1RG_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_813_03 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_0RF1LE_0LF0RB_1LB0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1LA_0LF1RE_0RF0LB_1RB0RF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_1LE0LD_1LF1LB_1RB0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1LA_1RE0RD_1RF1RB_1LB0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_05 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_06 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD---_1LE1LF_1RB0LD_1RA1LD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD---_1RE1RF_1LB0RD_1LA1RD_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_813_07 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD0RA_1RE0LE_1LD0LF_1LC0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD0LA_1LE0RE_1RD0RF_1RC0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RF_0RD0LE_1LB1LD_0LA0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LF_0LD0RE_1RB1RD_0RA0LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RF_1LB1LE_1RA0LC_1LC1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LF_1RB1RE_1LA0RC_1RC1LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1LA_1RF0LC_1LC1RA_---0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD1RA_1LF0RC_1RC1LA_---0LG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RD_1RA1LB_1RE0LF_1LC0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD1LD_1LA1RB_1LE0RF_1RC0LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_12 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0RB_1RE0RA_1LF0LE_0LB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD0LB_1LE0LA_1RF0RE_0RB0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD---_0LE1LD_0RF1RG_1RF0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0RD---_0RE1RD_0LF1LG_1LF0LA_1RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD1RB_1RE1LD_1RA0LE_1RD1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0RD1LB_1LE1RD_1LA0RE_1LD1RA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_15 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_0LF1LE_1LF0LD_1RG0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_0RF1RE_1RF0RD_1LG0RE_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_16 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RB1LE_1RC0LC_1RA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_1LB1RE_1LC0RC_1LA0LC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_17 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RB1LE_1RE0LC_1RA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_1LB1RE_1LE0RC_1LA0LC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_18 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD0RG_1RA0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD0LG_1LA0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_19 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD0RG_1RA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD0LG_1LA1LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_20 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD0RG_1RA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD0LG_1LA1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD1LD_1RA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD1RD_1LA0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_22 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD1LD_1RA0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD1RD_1LA0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_23 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD1LD_1RA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD1RD_1LA1LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_813_24 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD1LD_1RA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD1RD_1LA1LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
