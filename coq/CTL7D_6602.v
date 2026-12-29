(* CTL7D_6602.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6602) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6602_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE0LD_1LC1RF_0RD1RA_1LC---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LE0RD_1RC1LF_0LD1LA_1RC---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6602_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1RA0LE_---0LF_0RD1RA_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LD1RC_1LA0RE_---0RF_0LD1LA_1LF1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1LA_1LE1RF_1LG0LA_0RD0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1RA_1RE1LF_1RG0RA_0LD0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LE1LD_1RE0LB_1RG0RF_1RE---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0RE1RD_1LE0RB_1LG0LF_1LE---_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1LC1RE_1RF---_0RG0RA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1RC1LE_1LF---_0LG0LA_1LC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_05 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1LC_0RA1LC_1RF1LA_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD1RC_0LA1RC_1LF1RA_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_06 : ~halts (TM_from_str "1RB0LC_1LC0LC_0RD1LB_0RE1RD_1LA1RF_1RE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RC_0LD1RB_0LE1LD_1RA1LF_1LE0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6602_07 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0LE_1RE0RB_1LF0LF_1RA0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD0RE_1LE0LB_1RF0RF_1LA0RG_1RC1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1RB_1LA1LD_0RG1RF_0RC1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD1LB_1RA1RD_0LG1LF_0LC1LE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RE_1RC0LA_1LF---_0RG0RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LE_1LC0RA_1RF---_0LG0LB_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6602_10 : ~halts (TM_from_str "1RB0LE_0LC1LE_0LD1LC_0RA1LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0RD1RC_0LA1RC_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LD_1RA1RG_1LF1LE_0RG1RA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RD_1LA1LG_1RF1RE_0LG1LA_1LC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_12 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RG_1LF1RE_0LB0RD_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LG_1RF1LE_0RB0LD_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0LF_1LA1LB_0LF---_1LG0RA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0RF_1RA1RB_0RF---_1RG0LA_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_1LF1RE_0LA0RD_0LA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_1RF1LE_0RA0LD_0RA1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_0LF0LA_0RF0LG_1RA---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_0RF0RA_0LF0RG_1LA---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1RC0LA_1LC0LG_1RA---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1LC0RA_1RC0RG_1LA---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE1RE_0LA0RF_0LC---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE1LE_0RA0LF_0RC---_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_1RE0RF_1LF0LA_0RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_1LE0LF_1RF0RA_0LB0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RG_1LA1LF_---0LD_1RA0LC_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD1LG_1RA1RF_---0RD_1LA0RC_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1LE1RE_0LA0RD_1RB---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_1RE1LE_0RA0LD_1LB---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RA_1LE0RG_0LG1LA_1LD---_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LA_1RE0LG_0RG1RA_1RD---_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6602_22 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE0RD_1RC1RD_1RG1LF_0LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RE0LD_1LC1LD_1LG1RF_0RC0RF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6602_23 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD1RA_1LE0RG_1LF1LE_0RC0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD1LA_1RE0LG_1RF1RE_0LC0RE_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6602_24 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RB_0LE1LF_1RA0LD_1LA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LB_0RE1RF_1LA0RD_1RA---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
