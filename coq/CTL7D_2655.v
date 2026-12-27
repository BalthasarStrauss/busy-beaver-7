(* CTL7D_2655.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2655) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_00 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RB_1LE---_0LF1LF_1LA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1LB_1RE---_0RF1RF_1RA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_01 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LD1RC_0RE0RG_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_1RD1LC_0LE0LG_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_02 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RF_0LE0LD_1RE0RA_1RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA1LF_0RE0RD_1LE0LA_1LG0RA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD0RB_1LD1LA_0LF0LA_0RF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD0LB_1RD1RA_0RF0RA_0LF0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD---_1RE1RA_1LA0RG_1RD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD---_1LE1LA_1RA0LG_1LD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_05 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1LA_1RE0RD_1LC0LA_1LF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD1RA_1LE0LD_1RC0RA_1RF1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2655_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0LC_0LE0RA_---1RC_1LA1RE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0RC_0RE0LA_---1LC_1RA1LE_1LB0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LA0RE_1RA1LA_0LG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RA0LE_1LA1RA_0RG1RC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LA0RE_1RB1LA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RA0LE_1LB1RA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LA0RE_1RB1LE_1LG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RA0LE_1LB1RE_1RG---_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1LA1RE_0LA0LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RD_1RA1LE_0RA0RG_1LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1RF_1LA1RE_0LC1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1LF_1RA1LE_0RC1RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_1RB1LC_1RB1RD_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_1LB1RC_1LB1LD_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_0LB---_1LA1RE_1LC1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD0RC_0RB---_1RA1LE_1RC1RG_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_14 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_15 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE0LD_0LE0RA_1LC1LD_1LA---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LE0RD_0RE0LA_1RC1RD_1RA---_1LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2655_16 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LD0RC_1LE1LA_1LF---_0LG0LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RD0LC_1RE1RA_1RF---_0RG0RD_1LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_17 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_18 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_1RE0LG_0LA0LA_0LE1LB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LC_1LE0RG_0RA0RA_0RE1RB_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_19 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_1LE1RA_1LB1LE_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1RC_1RE1LA_1RB1RE_1LG0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_20 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RA_1RE1RC_1LA0LE_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LA_1LE1LC_1RA0RE_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_21 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RA_1LE0LD_1RA0LB_---0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LA_1RE0RD_1LA0RB_---0RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_22 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0LC_0LE0RD_0LG1LA_0RF1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD0RC_0RE0LD_0RG1RA_0LF1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2655_23 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1RG_1LE1RD_1RA0LE_0LE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1LG_1RE1LD_1LA0RE_0RE1RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2655_24 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RE_---1LE_0LG1RF_1LB0LA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0LE_---1RE_0RG1LF_1RB0RA_0LB0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
