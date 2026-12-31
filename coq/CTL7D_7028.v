(* CTL7D_7028.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7028) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7028_00 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD---_1LE0RG_0RF0RE_1LF1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD---_1RE0LG_0LF0LE_1RF1LA_0RB1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1RG0LE_0LF0RB_1LC---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_1LG0RE_0RF0LB_1RC---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_0RB0LF_0LE1RA_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_0LB0RF_0RE1LA_1LG0RA_---0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_03 : ~halts (TM_from_str "1RB0RC_1RC0RC_0LD0RD_0RA1LE_0LG0LF_1LC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LC_0RD0LD_0LA1RE_0RG0RF_1RC0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7028_04 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LA0LD_1LE1RG_0LC0LD_1RD---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RA0RD_1RE1LG_0RC0RD_1LD---_0LB1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_05 : ~halts (TM_from_str "1RB0RD_0LC1LE_1LD1RC_1RA0LB_1LF0LA_0LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RE_1RD1LC_1LA0RB_1RF0RA_0RA1RG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RE0LD_1LC0LD_1RA0LF_1RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LE0RD_1RC0RD_1LA0RF_1LE1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_07 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RF0LD_0RE1RG_0LB1RD_1RA0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LF0RD_0LE1LG_0RB1LD_1LA0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_08 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_0RE1LA_1LF1RF_1RA---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA0RB_0LE1RA_1RF1LF_1LA---_0LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_09 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LC_1LE1RF_1LC1LC_1RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RC_1RE1LF_1RC1RC_1LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7028_10 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD0RG_1LE0LD_1RA0RF_1RE0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD0LG_1RE0RD_1LA0LF_1LE0RC_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_11 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0RD_0LB0RF_1RA1LF_0LE1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0LD_0RB0LF_1LA1RF_0RE1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_12 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LC0LD_1RE1LF_0RE1RA_1RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RC0RD_1LE1RF_0LE1LA_1LC0RG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0RD_1LA1LB_1RC0RF_1RG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0LD_1RA1RB_1LC0LF_1LG0RB_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1LA1LB_1RG0RF_1RB0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1RA1RB_1LG0LF_1LB0RB_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_15 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1LG1RA_---0RF_0RC0LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1RG1LA_---0LF_0LC0RC_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7028_16 : ~halts (TM_from_str "1RB0RF_1LC0LE_---0LD_1LE0LC_1RA1LG_0RF1RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_---0RD_1RE0RC_1LA1RG_0LF1LD_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1LD_1LB0RB_1RA0LD_1LE1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1RD_1RB0LB_1LA0RD_1RE1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_18 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LG0LD_1RE---_0RE1RF_1LB0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RG0RD_1LE---_0LE1LF_1RB0RC_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_19 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD---_1LE0RE_1RA0LB_1LD0RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD---_1RE0LE_1LA0RB_1RD0LG_0LB0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7028_20 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LD_1RA1LE_0RC0RF_0RD0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RD_1LA1RE_0LC0LF_0LD0RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_21 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0RE_0RD1RA_0LE1LF_1LC0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1LD0LE_0LD1LA_0RE1RF_1RC0RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE1LD_1LA---_1LF0RB_0LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE1RD_1RA---_1RF0LB_0RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_23 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1LC0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1RC0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7028_24 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1RD_0RE1RD_0RF0LB_1LF1LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---1LD_0LE1LD_0LF0RB_1RF1RG_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
