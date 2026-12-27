(* CTL7D_3591.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3591) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RA_1LF0LC_1LC1LG_1RG1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LA_1RF0RC_1RC1RG_1LG1RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_1RE1LA_0LD---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_1LE1RA_0RD---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_02 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_0LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_0RA0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_03 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB---_0LG0LA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB---_0RG0RA_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_04 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RG0RD_1LA0LG_0RC1RF_---1RE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_1LG0LD_1RA0RG_0LC1LF_---1LE_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_05 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD0RB_1LA0LC_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD0LB_1RA0RC_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_06 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD---_1RE0LB_1LF0RA_1RE1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD---_1LE0RB_1RF0LA_1LE1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RF_1LE---_0LA1LB_1LC1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LF_1RE---_0RA1RB_1RC1LG_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3591_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LC_1LA0LF_0LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RC_1RA0RF_0RG---_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_09 : ~halts (TM_from_str "1RB1LD_0RC1LF_0LD1RE_1RC0LA_1LB0RG_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RF_0RD1LE_1LC0RA_1RB0LG_1RA1LF_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_10 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0LD_1LC1RE_0RB1RF_---1RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0RD_1RC1LE_0LB1LF_---1LG_1LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_11 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LA1RC_0LE1LF_0RC0LE_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RA1LC_0RE1RF_0LC0RE_1RG0RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_12 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RE0LA_1LC0LF_1RB0RB_0LG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1LE0RA_1RC0RF_1LB0LB_0RG1RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_13 : ~halts (TM_from_str "1RB1LD_1LC0LC_---1RA_1LA0LE_1LD0RF_1RG0RC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_---1LA_1RA0RE_1RD0LF_1LG0LC_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_14 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE0LD_1LA0LA_0RF1RC_0RG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LE0RD_1RA0RA_0LF1LC_0LG1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3591_15 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RC0RA_1LE1LG_1RE0LF_0LA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1LC0LA_1RE1RG_1LE0RF_0RA1RC_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_16 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RE1LD_0LC1LC_0RF1RA_---1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LE1RD_0RC1RC_0LF1LA_---1LG_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_17 : ~halts (TM_from_str "1RB1LD_1LC1LA_---0RD_1LG0LE_1LF0LA_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_---0LD_1RG0RE_1RF0RA_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_18 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RF1RA_---0LE_0RF0LA_1LC0RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1LF1LA_---0RE_0LF0RA_1RC0LC_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_19 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LA1LC_1RE0LE_1LC1RF_0RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RA1RC_1LE0RE_1RC1LF_0LG0RB_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3591_20 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_1RE1RB_0RA1RF_0RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_1LE1LB_0LA1LF_0LE1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_21 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LF0RB_1LE1RG_---1LC_0LA0LC_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RF0LB_1RE1LG_---1RC_0RA0RC_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_22 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE0RD_1LA0LE_1LA1LA_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LE0LD_1RA0RE_1RA1RA_0LC1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_23 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RE0RD_1LA0LE_1RF1LA_0LE---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LE0LD_1RA0RE_1LF1RA_0RE---_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3591_24 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RE1RA_---0RE_0LF1LE_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LE1LA_---0LE_0RF1RE_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
