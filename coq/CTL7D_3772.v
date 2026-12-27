(* CTL7D_3772.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3772) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_00 : ~halts (TM_from_str "1RB0LA_1RC0LE_0LD0RF_1RE1LD_1RA0LE_1RG0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0RD0LF_1LE1RD_1LA0RE_1LG0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3772_01 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RD_0LE1LA_0RA0LF_0LG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LD_0RE1RA_0LA0RF_0RG1LB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3772_02 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RD_0RG0LE_1RF1LE_0RA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LD_0LG0RE_1LF1RE_0LA1RD_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3772_03 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD1RF_1LE1RF_1RA1LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1LD1LF_1RE1LF_1LA1RE_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3772_04 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD0RE_0LA1LD_1RA0RF_0LF1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD0LE_0RA1RD_1LA0LF_0RF1RB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_05 : ~halts (TM_from_str "1RB0LB_0LC0LC_0LE1RD_1RE0LA_0RF1LC_1RG---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RC_0RE1LD_1LE0RA_0LF1RC_1LG---_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_06 : ~halts (TM_from_str "1RB0LB_0LC1LA_---1LD_0LE0LA_0RF0LG_1RG1LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_---1RD_0RE0RA_0LF0RG_1LG1RD_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_07 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA0LC_1RE0RF_0RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA0RC_1LE0LF_0LD0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_08 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0RG_1LE0LD_1RF0LD_1RB0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0LG_1RE0RD_1LF0RD_1LB0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_09 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE1LG_0LA1LF_0LA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE1RG_0RA1RF_0RA1LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_10 : ~halts (TM_from_str "1RB0LB_1LC0LA_---0LD_1RE0LA_0RF0RA_0RG1RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_---0RD_1LE0RA_0LF0LA_0LG1LE_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_11 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_0RF1RG_0LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_0LF1LG_0RA0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_12 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LD1RD_0RE1LB_1RF0RF_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_0RD1LD_0LE1RB_1LF0LF_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0RD_1RF1RC_1LC0RA_1LB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0LD_1LF1LC_1RC0LA_1RB1LG_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3772_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE0LG_1LA0LE_1RB0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE0RG_1RA0RE_1LB0LC_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB1LD_1LE0LB_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB1RD_1RE0RB_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_16 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1RB0RC_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1LB0LC_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_17 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RE0LD_1LE0RG_1LF1RC_1LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LE0RD_1RE0LG_1RF1LC_1RG0RA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RG0LD_1RA0LA_0RF---_1LF1RC_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LG0RD_1LA0RA_0LF---_1RF1LC_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RG0LD_1RA0LA_0RF---_1LF1RC_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LG0RD_1LA0RA_0LF---_1RF1LC_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_20 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE1LD_0LE0LC_1RA1RG_1RB0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE1RD_0RE0RC_1LA1LG_1LB0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_21 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0LF1RE_1RC0RF_---0LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0RF1LE_1LC0LF_---0RB_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_22 : ~halts (TM_from_str "1RB0LB_1RC---_1LD1RC_1LE0LD_1RE0RF_0RG1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD1LC_1RE0RD_1LE0LF_0LG1RC_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_23 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RA_0LA0LE_1LG0LF_0RG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LA_0RA0RE_1RG0RF_0LG0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3772_24 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LF_1RG1RA_1LF---_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0RF_1LG1LA_1RF---_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
