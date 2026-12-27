(* CTL7D_5852.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5852) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_00 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RC_0RC1LE_1LF0LF_0LA1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1LC_0LC1RE_1RF0RF_0RA1RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_01 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_0RA1LE_1LB0LF_0LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_1RB1LC_0LA1RE_1RB0RF_0RG1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_02 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_1RB1LC_1LE0RE_0RA1RF_0RG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_03 : ~halts (TM_from_str "1RB0RD_0RC1LF_0RD1RC_1LE0RG_1RB---_1LD0LB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_0LD1LC_1RE0LG_1LB---_1RD0RB_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_04 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RA_1LE0RF_1RC0LC_1LD1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD1LA_1RE0LF_1LC0RC_1RD1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_05 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RB_0LE0RC_1RC1LF_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LB_0RE0LC_1LC1RF_0RG---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5852_06 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LC_0RE0LF_1LF1RA_1LC1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1LD0RC_0LE0RF_1RF1LA_1RC1LC_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_0RF0RB_1LD0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_0LF0LB_1RD0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_08 : ~halts (TM_from_str "1RB0RD_1LC0LC_0RA1LB_0RE1RD_1LF1RG_0RC---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_0LA1RB_0LE1LD_1RF1LG_0LC---_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_09 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LG1LA_1LF1RE_1RD0RE_1LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_0RG1RA_1RF1LE_1LD0LE_1RC1RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_10 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_1RE0RF_1LA---_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_1LE0LF_1RA---_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0LE1RB_1LD0RG_0RE---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0RE1LB_1RD0LG_0LE---_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE0RF_1LF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE0LF_1RF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1LD0LE_1RE1LF_1LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1RD0RE_1LE1RF_1RG0LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RA_1RE0RF_1LA---_0RB1LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LA_1LE0LF_1RA---_0LB1RF_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_15 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RB0RE_1RF1RB_1LB---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LB0LE_1LF1LB_1RB---_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_16 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RB0LC_1LE1RG_0LE1LF_1RC0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LB0RC_1RE1LG_0RE1RF_1LC0RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_17 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0RD_0LG0RB_1LF---_0RA1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE0LD_0RG0LB_1RF---_0LA1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_18 : ~halts (TM_from_str "1RB0RD_1LC1RE_0RG0LD_0LE0LE_1RF0LC_0RA---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0LG0RD_0RE0RE_1LF0RC_0LA---_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_19 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RA_0RA0LE_1LF0LD_0LC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LA_0LA0RE_1RF0RD_0RC0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_20 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LD---_0RD0RE_1LA0RB_0LF1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_0RD---_0LD0LE_1RA0LB_0RF1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_21 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RC_1LB0RE_---1RD_0RA1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LC_1RB0LE_---1LD_0LA1RG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_22 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF0RD_1LE1LB_1LC1RA_1RD0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RF0LD_1RE1RB_1RC1LA_1LD0RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_23 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD0LB_1LE---_1LF0RE_1RG0RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD0RB_1RE---_1RF0LE_1LG0LA_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5852_24 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RF1LA_---1LE_1LC1LB_0RG1RF_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_0LF1RA_---1RE_1RC1RB_0LG1LF_1LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
