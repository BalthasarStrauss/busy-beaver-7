(* CTL7D_2908.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2908) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_00 : ~halts (TM_from_str "1RB1LF_0LC1LC_1RE1LD_1RE0LG_1LF0RC_---1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_1LE1RD_1LE0RG_1RF0LC_---1RA_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_01 : ~halts (TM_from_str "1RB1LF_0LC1LD_1RE1RD_1LB0LA_0RC0RE_1LF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_1LE1LD_1RB0RA_0LC0LE_1RF1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2908_02 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RE1RD_0RB0LD_1LF0RC_1RE1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1LE1LD_0LB0RD_1RF0LC_1LE1RC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_03 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1LC_1LE1RD_1RF0LC_1RA0RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1RC_1RE1LD_1LF0RC_1LA0LG_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1LB1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1RB1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_05 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD1RG_0RE---_1RF0LE_0LA1LA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0LD1LG_0LE---_1LF0RE_0RA1RA_1LE0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LA_1LE1RB_1RA1LE_0LC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RA_1RE1LB_1LA1RE_0RC1RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD1RB_1LE1LC_0RC1LA_0LG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_0RD1LB_1RE1RC_0LC1RA_0RG0RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LA_0RE1RG_1RC0RF_1LA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RA_0LE1LG_1LC0LF_1RA0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_09 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD---_1LE0LF_1RG1RA_0LD0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD---_1RE0RF_1LG1LA_0RD0RD_0LD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_10 : ~halts (TM_from_str "1RB1LF_1LC---_1RF1LD_0LE0RC_0RB0RG_1RD0LA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LF1RD_0RE0LC_0LB0LG_1LD0RA_1LE1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_11 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RA1LD_1LE1LC_1RC0RC_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LA1RD_1RE1RC_1LC0LC_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_12 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LE0LD_0LE1LB_1RA1LC_1LG0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0RE0RD_0RE1RB_1LA1RC_1RG0LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_1LE---_1LA1LG_0RF0RC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE0RD_1RE---_1RA1RG_0LF0LC_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_1RB0RE_0LC0LF_0RE0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_1LB0LE_0RC0RF_0LE0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_15 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA1RD_0RB1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA1LD_0LB1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_16 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RA0LD_0LC0RE_1LB1RA_---0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LA0RD_0RC0LE_1RB1LA_---0RG_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_17 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RA0LA_0RE0RF_0RG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LA0RA_0LE0LF_0LG0LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_18 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1LA_0RG1RE_0RC0RB_0LE0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA1RA_0LG1LE_0LC0LB_0RE0LA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA0LB_0RA0RG_0LD0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA0RB_0LA0LG_0RD0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_20 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RD0LB_1RE0RC_1LC0RB_1LA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1LD0RB_1LE0LC_1RC0LB_1RA1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_21 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC1RG_1LC0LA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC1LG_1RC0RA_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_22 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD0LG_1LE1RB_1LA1LE_---1LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RC_0LD0RG_1RE1LB_1RA1RE_---1RD_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_23 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RD_1LB1RG_1RF0LB_0RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LD_1RB1LG_1LF0RB_0LA0LE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2908_24 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD1RE_0LA1LD_0RG1LB_0LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD1LE_0RA1RD_0LG1RB_0RB0LD_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
