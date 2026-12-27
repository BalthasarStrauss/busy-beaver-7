(* CTL7D_3249.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3249) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_0RG1RF_0RC---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_0LG1LF_0LC---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0LD_1LB1LD_1RA0LF_1RC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LE0RD_1RB1RD_1LA0RF_1LC1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_02 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_1RE1LB_1LE0RF_1RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_1LE1RB_1RE0LF_1LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_0RE1RB_1RF1RG_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_0LE1LB_1LF1LG_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LG1LD_1LE0LF_1RF0RA_0LD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RG1RD_1RE0RF_1LF0LA_0RD1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_05 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA1LD_1LC0LC_0RG1LF_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LA1RD_1RC0RC_0LG1RF_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_06 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0RD_1LB0LD_---0RF_0RC0LF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0LD_1RB0RD_---0LF_0LC0RF_0LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3249_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LF0LD_1LA1RB_1RB0RB_0LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RF0RD_1RA1LB_1LB0LB_0RG0RE_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RB1LD_1LC1LF_0RA0LB_0LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LB1RD_1RC1RF_0LA0RB_0RG0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA1RB_1LF0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA1LB_1RF0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LE1LD_1LC0LC_1RA0RF_0RG1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RE1RD_1RC0RC_1LA0LF_0LG1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_11 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RA_1LG0LE_0RC0LF_0LD0LG_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LA_1RG0RE_0LC0RF_0RD0RG_1RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3249_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RE_1LE0LD_1RF0LD_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0LE_1RE0RD_1LF0RD_0LA0LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_13 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD0RC_0LG0RA_1LF1RG_---0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_1RD0LC_0RG0LA_1RF1LG_---0RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3249_14 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD---_1LE1RG_1RG0LF_1LA1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD---_1RE1LG_1LG0RF_1RA1RF_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_15 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LB1RE_1RC1RB_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RB1LE_1LC1LB_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_16 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LA1LD_0LE---_0RC1LB_0RG0RE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RA1RD_0RE---_0LC1RB_0LG0LE_1RE1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_17 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1LC_0RE0LF_0LB1RE_1LC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RD1RC_0LE0RF_0RB1LE_1RC1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_18 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RG1LD_0RE0LA_---1LF_1LC1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LG1RD_0LE0RA_---1RF_1RC1LG_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_19 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RD0LB_1LB1RE_1RA1LB_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1LD0RB_1RB1LE_1LA1RB_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_20 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_0LE1LF_1RA---_1LD0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_0RE1RF_1LA---_1RD0RG_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_21 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1LC_1LE0LA_0RF0LE_1LD0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0RD1RC_1RE0RA_0LF0RE_1RD0LG_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_22 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LE_1LE0LC_1RA0LD_0RG1RB_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1RE_1RE0RC_1LA0RD_0LG1LB_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_23 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LC_0RE0LD_0LF1RG_1RG0LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RC_0LE0RD_0RF1LG_1LG0RC_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3249_24 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RG_1LE1LA_1RD0LB_0RD0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LG_1RE1RA_1LD0RB_0LD0LA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
