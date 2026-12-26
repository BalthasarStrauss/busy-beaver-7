(* CTL7D_2173.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2173) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LG_1RE0RG_1LA0LE_1RB---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1RG_1LE0LG_1RA0RE_1LB---_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_---1LA_1RA0LA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_---1RA_1LA0RA_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0RA0LC_1LA1RD_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_0LA0RC_1RA1LD_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_---1LA_0LB1RG_0LB1RE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LD_---1RA_0RB1LG_0RB1LE_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2173_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RF_1RE0LG_0LA1LE_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LF_1LE0RG_0RA1RE_0LA1LF_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_1LA0RG_1LA0LA_1RB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LD_1RA0LG_1RA0RA_1LB0RA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1LF0LE_1LD0LD_1LA0RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_1RF0RE_1RD0RD_1RA0LA_0LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0LA1LA_1RF0LA_0RD---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0RA1RA_1LF0RA_0LD---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1RE0LA_1LF0RE_0LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1LE0RA_1RF0LE_0RA0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_0LA---_1LF1LE_1LA1RF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LB_0RA---_1RF1RE_1RA1LF_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_10 : ~halts (TM_from_str "1RB0LE_1RC1LC_0RD0LC_0RE---_1LF1RG_1LA0LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_0LD0RC_0LE---_1RF1LG_1RA0RF_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_11 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1LE1RB_0LF0LB_1RD0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1LG_1RE1LB_0RF0RB_1LD0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_12 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RF_1LB0RE_1RC0LA_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LF_1RB0LE_1LC0RA_1LG1LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0LF_1LE0RG_1RD1LF_1LA1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0RF_1RE0LG_1LD1RF_1RA1RE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RA_0LF0LA_1RG0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LA_0RF0RA_1LG0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_15 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LG0LF_0RC0LD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RG0RF_0LC0RD_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_17 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD---_0LD1LA_1RF1LE_0RB0RD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD---_0RD1RA_1LF1RE_0LB0LD_1RD0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_18 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0RD_1LC1LD_0RG1LA_0RB0LE_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LE0LD_1RC1RD_0LG1RA_0LB0RE_1RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_19 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE---_1RC0RC_1LA0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE---_1LC0LC_1RA0RG_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_20 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1LC_0RF1LE_1RF1LD_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_0LD1RC_0LF1RE_1LF1RD_1LA0RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_21 : ~halts (TM_from_str "1RB0LF_0LC1RF_---1LD_1RE0RD_0LG0LB_1RA0LD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_---1RD_1LE0LD_0RG0RB_1LA0RD_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_22 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LG_0RE1LC_1LA1RE_1RC1RD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RG_0LE1RC_1RA1LE_1LC1LD_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_23 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD0RA_1LE---_1LF0LE_0LG0LA_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD0LA_1RE---_1RF0RE_0RG0RA_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2173_24 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RF_1LE0RC_0LF0LD_1RG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LF_1RE0LC_0RF0RD_1LG0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
