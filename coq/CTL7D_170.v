(* CTL7D_170.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 170) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LB1LD_1RG0RF_1LC1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA0RD_0RB1RD_1LG0LF_1RC1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_1LE1LD_0RA1LB_0RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_1RE1RD_0LA1RB_0LG0LA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_0RE1LD_1RE0LA_0RB---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_0LE1RD_1LE0RA_0LB---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1RD_0RC0LC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE1LD_0LC0RC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1RD_1LC0RC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE1LD_1RC0LC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LF0LD_0RE0LF_1RD0RG_0LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RF0RD_0LE0RF_1LD0LG_0RD1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_170_06 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RB0LD_1LE0LD_0RA0LE_0RC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LB0RD_1RE0RD_0LA0RE_0LC1LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RB0LD_0LE0LC_1RE0RA_---1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LB0RD_0RE0RC_1LE0LA_---1LG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LA0LD_0RE0LB_1RA0RG_0LC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RA0RD_0LE0RB_1LA0LG_0RC0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_09 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0LD_0LB0RG_0RA---_1LG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0RD_0RB0LG_0LA---_1RG0RD_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_10 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD0LD_0LB1RE_1RC0RA_0RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LD0RD_0RB1LE_1LC0LA_0LG0RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_170_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RD1LD_1LB1LA_1LG0RA_1LD0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LD1RD_1RB1RA_1RG0LA_1RD0LE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA1LD_0LE1LG_1LB0LA_0RF0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LA1RD_0RE1RG_1RB0RA_0LF0LC_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_170_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB1LD_1LB1RF_1LG0RA_1LD0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB1RD_1RB1LF_1RG0LA_1RD0LE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RA0RA_0LC0LF_0RB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LA0LA_0RC0RF_0LB1LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_15 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RG0RA_0LC0LF_0RB1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LG0LA_0RC0RF_0LB1LC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_16 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF0LD_1LE---_1LF0LG_1RG0RC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF0RD_1RE---_1RF0RG_1LG0LC_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_17 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RB0LD_1LE---_1LC1LE_1RG0RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LB0RD_1RE---_1RC1RE_1LG0LA_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_18 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_0RG1RE_0RF---_0LC0LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_0LG1LE_0LF---_0RC0RG_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_1RE1LC_1LE1LF_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE0RD_1LE1RC_1RE1RF_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RF0LD_0LE1LE_1RE0LB_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0LF0RD_0RE1RE_1LE0RB_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_21 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RE1LD_0LE0RF_0RB1RA_1RG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LE1RD_0RE0LF_0LB1LA_1LG0RB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LB_1RE0LG_0RF---_0RA0LD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RB_1LE0RG_0LF---_0LA0RD_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LB_1RE0LG_0RF---_0RA0LD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RB_1LE0RG_0LF---_0LA0RD_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_170_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LG0LD_1RA0LE_1LB0LF_0LE0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RG0RD_1LA0RE_1RB0RF_0RE0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
