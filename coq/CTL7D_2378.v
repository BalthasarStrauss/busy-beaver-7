(* CTL7D_2378.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2378) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_00 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RG1RD_0RB1LE_---0LF_1RD0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LG1LD_0LB1RE_---0RF_1LD0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_01 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_02 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_1LF0LE_0RB0LD_1RF0RD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_1RF0RE_0LB0RD_1LF0LD_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_03 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RD_1LE0RG_1RB0LF_1LE0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LD_1RE0LG_1LB0RF_1RE0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_04 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RE1LA_0RF1RA_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LE1RA_0LF1LA_1LB1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2378_05 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LC0RD_1RF0LE_1LA0RB_1RE0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RC0LD_1LF0RE_1RA0LB_1LE0RD_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2378_06 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RE_1RG1LA_0RC0RF_1LE1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LE_1LG1RA_0LC0LF_1RE1RB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_07 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1RF_0LE1RC_1RA1LE_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1LF_0RE1LC_1LA1RE_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_08 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RF_1LE1LD_0LF0LE_0RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LF_1RE1RD_0RF0RE_0LG0LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RA_1LE1LD_0LF0LG_0RB---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LA_1RE1RD_0RF0RG_0LB---_1RD0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_10 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_1RE0LA_1RF0RD_1LA1RE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_---1RD_1LE0RA_1LF0LD_1RA1LE_1LB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_0LE0LA_1RF1LE_0RG0RA_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_---1RD_0RE0RA_1LF1RE_0LG0LA_1RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_12 : ~halts (TM_from_str "1RB0LB_0LC1LA_0RD1LB_1LE---_0RF0LB_0RG1RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_0LD1RB_1RE---_0LF0RB_0LG1LE_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_13 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LA0LA_1RE0RC_1LF0LE_---1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RA0RA_1LE0LC_1RF0RE_---1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RE_1LE0LG_0LA1LE_---0LD_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LE_1RE0RG_0RA1RE_---0RD_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_15 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_0RF1RG_1LG0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_0LF1LG_1RG0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_16 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD0LB_0RA0RE_0LE0RF_1RC---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LD0RB_0LA0LE_0RE0LF_1LC---_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_17 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_1LE0RF_0LA1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_1RE0LF_0RA1LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0LD_1RE1LF_1RA0RC_1LC---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RG0RD_1LE1RF_1LA0LC_1RC---_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1LC1LB_0RG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1RC1RB_0LG1LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_20 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1RD_0RC1RA_1LF1LG_0LA1LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RE1LD_0LC1LA_1RF1RG_0RA1RE_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_21 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1RC_1LA1LD_0RG1RF_1LC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1LC_1RA1RD_0LG1LF_1RC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_22 : ~halts (TM_from_str "1RB0LC_0LC0RG_1RE1LD_0LC1LC_0RA1LF_---1RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1LE1RD_0RC1RC_0LA1RF_---1LA_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_23 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LD0RB_1RE1LA_1LG1RA_0RC0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RD0LB_1LE1RA_1RG1LA_0LC0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2378_24 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LG_1LE0RE_1RF0LG_1RD0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD1RG_1RE0LE_1LF0RG_1LD0LE_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
