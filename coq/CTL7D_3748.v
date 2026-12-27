(* CTL7D_3748.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3748) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LF0LD_0LE1LC_1RD0LF_1RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RF0RD_0RE1RC_1LD0RF_1LA0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE1RD_1RF1LE_1LF0LF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0LE1LD_1LF1RE_1RF0RF_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RG0LD_0RE---_1LF0RA_0LB0LG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LG0RD_0LE---_1RF0LA_0RB0RG_1LD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LD_1RA1RA_0LB1LB_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RD_1LA1LA_0RB1RB_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB1LC_1RA1LB_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_0RB1RC_1LA1RB_1LG---_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_0LG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_0RG1LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RG0LD_1RA1LE_0LA0LC_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LG0RD_1LA1RE_0RA0RC_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB1LD_0LC1LG_1RG0RA_1LD---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LB1RD_0RC1RG_1LG0LA_1RD---_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0LE0LF_1RE0RF_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RC_0RE0RF_1LE0LF_1LA0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_09 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD1RA_1RE1RA_1LA0RG_1LB1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1LD1LA_1LE1LA_1RA0LG_1RB1RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LE0LF_1LB0LE_1LB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1LD0LA_1RE0RF_1RB0RE_1RB1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_11 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD1RA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD1LA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1LE_1RE0LB_---1RA_1RE0RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1RE_1LE0RB_---1LA_1LE0LG_1RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_13 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_14 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LC_---1LE_0LF1RF_1RG0LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1RC_---1RE_0RF1LF_1LG0RD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_15 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1LF_1LB0LE_1LG0LC_1LC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1RF_1RB0RE_1RG0RC_1RC1LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3748_16 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1LE0LC_1LF0LF_1RC0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD0LA_1RE0RC_1RF0RF_1LC0RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_17 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG1RE_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG1LE_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_18 : ~halts (TM_from_str "1RB0RG_0LC---_0LG0LD_1RA1LE_0LF1LC_1LD0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RG0RD_1LA1RE_0RF1RC_1RD0RF_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_19 : ~halts (TM_from_str "1RB0RG_0LC---_1RA0LD_1RE1LF_1RC1RG_1LC1LE_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LA0RD_1LE1RF_1LC1LG_1RC1RE_1RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_20 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RA1LD_0LE0LF_1LB0RD_0RC---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1LA1RD_0RE0RF_1RB0LD_0LC---_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3748_21 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RF1RD_1LE---_0LC0LE_0RA1RA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LG_1LF1LD_1RE---_0RC0RE_0LA1LA_0LB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_22 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE0LE_1RF0LD_0RC1LF_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_1RE0RE_1LF0RD_0LC1RF_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_23 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF1RD_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF1LD_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3748_24 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RF_1LE1RE_1LB0LD_1RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LF_1RE1LE_1RB0RD_1LA1LF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
