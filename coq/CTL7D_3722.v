(* CTL7D_3722.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3722) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_00 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_0RE0RG_0LF1RE_---0RC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_0LE0LG_0RF1LE_---0LC_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_01 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LB_0LE0RG_1RF1LE_---1RA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RB_0RE0LG_1LF1RE_---1LA_0RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0RE_0RF1LE_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0LE_0LF1RE_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_03 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LB0RF_1RD1RD_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA0RB_1RB0LF_1LD1LD_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0RA_1LE0RF_1LC0LD_1LD1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1LA0LA_1RE0LF_1RC0RD_1RD1LG_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_05 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LF0LD_1RE0RB_1RA0LG_1LE0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_0RF0RD_1LE0LB_1LA0RG_1RE0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0LD_0LE0LC_1RF0LG_0RB0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0RD_0RE0RC_1LF0RG_0LB0LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LF_0RG1RE_1LF0RA_0LC1LC_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD0RF_0LG1LE_1RF0LA_0RC1RC_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_08 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1LE_1LC0LE_1LG1RF_0RE0RA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD1RE_1RC0RE_1RG1LF_0LE0LA_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_09 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD1LG_1RE1RF_0RF---_1LC0LB_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_0LD1RG_1LE1LF_0LF---_1RC0RB_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RB_0RE0RA_1LF1LG_1LB0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LB_0LE0LA_1RF1RG_1RB0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LC_1RG0RE_---1LA_0LB1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD1RC_1LG0LE_---1RA_0RB1RB_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LF_1LE1RB_1LC1LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD0RF_1RE1LB_1RC1RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_13 : ~halts (TM_from_str "1RB1RE_0LB0RC_0RD---_1LE1RB_1LF0RE_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_0LD---_1RE1LB_1RF0LE_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3722_14 : ~halts (TM_from_str "1RB1RE_0LC0LG_---1LD_1RE0LF_0RE1RA_1LB1LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_---1RD_1LE0RF_0LE1LA_1RB1RE_1RD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_15 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RG1RD_1LE---_0RG0LF_1LB0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LG1LD_1RE---_0LG0RF_1RB0RA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3722_16 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RD0LD_1LC1LE_1RA0RC_1LD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0LD0RD_1RC1RE_1LA0LC_1RD1LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_17 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LF1LD_1RC1RA_1RD0LF_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RF1RD_1LC1LA_1LD0RF_1RA0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_18 : ~halts (TM_from_str "1RB1RE_0LC1LB_---1LD_1RE0LG_1RF0RD_1RA0RF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_---1RD_1LE0RG_1LF0LD_1LA0LF_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_19 : ~halts (TM_from_str "1RB1RE_0LC1RA_0RF0LD_1LE1LD_1RB0LF_1LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_0LF0RD_1RE1RD_1LB0RF_1RD0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_20 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0LC_0RA1LF_0RF1RA_1LC0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0RC_0LA1RF_0LF1LA_1RC0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD---_1LE1LD_0LF0LD_1LA0RA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD---_1RE1RD_0RF0RD_1RA0LA_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_22 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD1RB_0LA---_1LA1LF_0LE1LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD1LB_0RA---_1RA1RF_0RE1RE_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_23 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD0RF_0RA1RE_1LF1RD_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RD0LF_0LA1LE_1RF1LD_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3722_24 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_0LE1LC_1RF1LG_0RA0LC_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_0RE1RC_1LF1RG_0LA0RC_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
