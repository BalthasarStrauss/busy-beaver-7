(* CTL7D_818.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 818) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_0RG0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_0LG0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RG0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LG0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0LA_1LF0RE_1LC0RF_1RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD0RA_1RF0LE_1RC0LF_1LA0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_03 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1RE_1LF0RE_1LC0RF_1RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD1LE_1RF0LE_1RC0LF_1LA0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1RE_1LF0RE_1LC0RF_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD1LE_1RF0LE_1RC0LF_1LA0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD0RB_1RE0LF_1LD1RA_1LB0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0LD0LB_1LE0RF_1RD1LA_1RB0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD---_1RA1LE_0RF0LD_1RD0LC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD---_1LA1RE_0LF0RD_1LD0RC_0LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_818_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LF_0LE1LD_0RA0LF_0LD0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RF_0RE1RD_0LA0RF_0RD0LD_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RB_1LB1LD_1RA0LF_1LC0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LB_1RB1RD_1LA0RF_1RC0RE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RB_1LB1LD_1RA0LF_1LC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LB_1RB1RD_1LA0RF_1RC0RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LB_1RA0LC_---0RF_1LC1RB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1RB_1LA0RC_---0LF_1RC1LB_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_818_11 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RA_---0LE_0RF1LF_0LG0LF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LA_---0RE_0LF1RF_0RG0RF_0LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RA_---1LB_0RD0LF_1RG1LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LA_---1RB_0LD0RF_1LG1RF_1LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_13 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RA_1LA0LD_1LF0LA_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LA_1RA0RD_1RF0RA_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_14 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LB1LF_0RA1LC_1LC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1LD0RF_1RB1RF_0LA1RC_1RC0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_818_15 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RD_1RA1LE_1LC0LE_0LG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD0LD_1LA1RE_1RC0RE_0RG1LF_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_16 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RD_1RB0LE_1RA1LD_0LA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD0LD_1LB0RE_1LA1RD_0RA1LE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_818_17 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD---_1RG1LE_1RA1LF_1LD0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD---_1LG1RE_1LA1RF_1RD0RE_1RD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_18 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_1LF1LE_0RA1LB_0RA0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_1RF1RE_0LA1RB_0LA0RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_19 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_1LF1LE_1LA1LB_0RA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_1RF1RE_1RA1RB_0LA0RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_20 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LD_0LA0LE_1LC0RA_0RB0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RD_0RA0RE_1RC0LA_0LB0LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_21 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LE_1RF0LC_1RE1LC_1RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RE_1LF0RC_1LE1RC_1LA0LD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_22 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LF_1LE0LE_1RF0LD_1RC0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RF_1RE0RE_1LF0RD_1LC0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_23 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_818_24 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_1LC1LE_1LC0LF_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD0RE_1RC1RE_1RC0RF_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
