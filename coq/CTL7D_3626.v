(* CTL7D_3626.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3626) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_00 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD0RD_0LE1LG_0RF1LC_1RA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD0LD_0RE1RG_0LF1RC_1LA0RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_01 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LE0LF_1RA0LD_1LD0RA_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RE0RF_1LA0RD_1RD0LA_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_02 : ~halts (TM_from_str "1RB0RE_0RC1LC_1RD1LE_1LE0LF_1RA0LD_1LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1LD1RE_1RE0RF_1LA0RD_1RG1RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_03 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RC_1LA1LF_1LC1LE_---1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LC_1RA1RF_1RC1RE_---1RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_04 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LE1LD_0LC0LC_0LF1RF_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RE1RD_0RC0RC_0RF1LF_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_0RE0LF_0LG1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_0LE0RF_0RG1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1RA0LF_0RG1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1LA0RF_0LG1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1LF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1RF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_08 : ~halts (TM_from_str "1RB0RE_1LC1LD_---1RB_1LA0LE_1RF0LF_0RG1LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_---1LB_1RA0RE_1LF0RF_0LG1RC_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LB_1RA0LB_0RD1RF_0RE0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RB_1LA0RB_0LD1LF_0LE0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LD_0LE0LC_0RF1RB_1RE0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RD_0RE0RC_0LF1LB_1LE0LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LD_1RA1LC_---1RF_1RG0RB_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RD_1LA1RC_---1LF_1LG0LB_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LE1LD_1RC0LC_0LF1RF_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1RE1RD_1LC0RC_0RF1LF_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_13 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LE0LD_0RA0LG_1LF1LE_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RE0RD_0LA0RG_1RF1RE_1LG0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0LE1LD_1RF0LE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0RE1RD_1LF0RE_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_15 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_1LC1LE_1LD1RA_1LC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_1RC1RE_1RD1LA_1RC1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0LB_0RD1RF_0RB---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0RB_0LD1LF_0LB---_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD1LC_1RF0LE_0LC1LE_---0RA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD1RC_1LF0RE_0RC1RE_---0LA_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_1LB1RF_---0LF_0RA1RD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_1RB1LF_---0RF_0LA1LD_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_19 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_1LE1LD_1LF0LE_0RG1LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_1RE1RD_1RF0RE_0LG1RC_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_20 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0LC_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD0RC_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_21 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RG_1RE0LC_1RF1LE_1LG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LG_1LE0RC_1LF1RE_1RG1LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_22 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0RF_0LB0LA_1LD1RG_0RE0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0LF_0RB0RA_1RD1LG_0LE0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3626_23 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1RG_1RA0LE_0LA1LF_0LD0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1LG_1LA0RE_0RA1RF_0RD0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3626_24 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD1LD_0LE0LC_1LB1LF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD1RD_0RE0RC_1RB1RF_1LG1RC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
