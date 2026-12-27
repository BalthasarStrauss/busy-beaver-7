(* CTL7D_3965.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3965) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3965_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LF_1LA0LG_1RB0LE_1LG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RF_1RA0RG_1LB0RE_1RG---_1RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0LG_1LE0LB_1LA1LC_1RB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0RG_1RE0RB_1RA1RC_1LB1RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_02 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LF_0RC1LE_1LA1RE_0LC1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RF_0LC1RE_1RA1LE_0RC1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_03 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RF0RE_1RD0LE_1LG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LF0LE_1LD0RE_1RG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_04 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_1RB1RE_1LE0RF_0LF1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_1LB1LE_1RE0LF_0RF1LD_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3965_05 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LF_1RA1RE_0RG0RC_0RA0LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RF_1LA1LE_0LG0LC_0LA0RA_1RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_06 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_1RG1RF_1RC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_1LG1LF_1LC0RC_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LF_0RE0LD_1LB0LC_0RE0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RF_0LE0RD_1RB0RC_0LE0LG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LA_---0LE_1RF0LF_0RG1LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RA_---0RE_1LF0RF_0LG1RD_0RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_0LA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_0RA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_---0LB_0RF1RA_0RD1RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_---0RB_0LF1LA_0LD1LG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF1LA_0LG0RE_0RB1RA_1RB0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF1RA_0RG0LE_0LB1LA_1LB0RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1RB1RA_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1LB1LA_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LG1LD_1LA0LG_1RD1RF_---0RC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RG1RD_1RA0RG_1LD1LF_---0LC_0LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_---1LD_1LE1LG_0LF0LE_1LA1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---1RD_1RE1RG_0RF0RE_1RA1LF_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_15 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LB_0RE1LG_1RB1LE_0LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RB_0LE1RG_1LB1RE_0RA0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_16 : ~halts (TM_from_str "1RB1LC_1LC1LB_1LG0LD_1LE0LA_1RF1LE_1LB0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_1RG0RD_1RE0RA_1LF1RE_1RB0LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_17 : ~halts (TM_from_str "1RB1LC_1LC1LE_1RF0LD_1RE0LB_0LB1RA_0RD1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_1LF0RD_1LE0RB_0RB1LA_0LD1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_18 : ~halts (TM_from_str "1RB1LC_1LC1LF_0RD0LB_0RA1RE_1RC0LE_1RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0LD0RB_0LA1LE_1LC0RE_1LE1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_19 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD1LC_0RA0LG_1RB0RF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_0RD1RC_0LA0RG_1LB0LF_1LA1LB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_20 : ~halts (TM_from_str "1RB1LC_1LC1RF_---1LD_0LE1LB_1LA0LE_0RG0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_---1RD_0RE1RB_1RA0RE_0LG0RA_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_21 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LD0LD_0LE0LC_1RE0LB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RD0RD_0RE0RC_1LE0RB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_22 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0RE---_0RF0LG_1LF0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RE_0LE---_0LF0RG_1RF0RG_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_23 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD1RE_1LA1RD_0RG1LF_0LB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD1LE_1RA1LD_0LG1RF_0RB0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3965_24 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LA1LA_0RF0RG_1RD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RA1RA_0LF0LG_1LD0LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
