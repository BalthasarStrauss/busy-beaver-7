(* CTL7D_2872.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2872) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0RA_0LA1LD_1RC1LF_---1LA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0LA_0RA1RD_1LC1RF_---1RA_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_01 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RF_1RB0LA_0LA1LE_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LF_1LB0RA_0RA1RE_1LG1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_03 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RF_1LA0LD_0LF1LA_0RC1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LF_1RA0RD_0RF1RA_0LC1RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1LA_0LC---_1LA0LC_0RG0RC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD1RA_0RC---_1RA0RC_0LG0LC_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LD_0LF0RA_0LC---_1LA1RC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RD_0RF0LA_0RC---_1RA1LC_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1LC_1LE0RA_1LA0LF_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1RC_1RE0LA_1RA0RF_1LA0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_07 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LG_1RE1RG_1LA0RB_0RC0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RG_1LE1LG_1RA0LB_0LC0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_08 : ~halts (TM_from_str "1RB1LF_0LC0RA_---1LD_1LE1RA_1RD0LB_0RD0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LA_---1RD_1RE1LA_1LD0RB_0LD0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LC_0RF1LE_0LD---_0LG0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RC_0LF1RE_0RD---_0RG0LB_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_10 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD0LF_0RE---_1RF1RG_1LF1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD0RF_0LE---_1LF1LG_1RF1RA_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RA_0LE---_1LG0RF_1RA0LC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0LA_0RE---_1RG0LF_1LA0RC_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_12 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1RA_1LE0RG_0LA0LD_1RF0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1LA_1RE0LG_0RA0RD_1LF0LE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_13 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC1LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_14 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_1RD0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_1LD0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_15 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0LD_1RE1LG_1LA0LF_0LB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0RD_1LE1RG_1RA0RF_0RB0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_16 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD---_1RE0RF_1LA1LA_1LA0LE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD---_1LE0LF_1RA1RA_1RA0RE_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_17 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1RF1LB_0LF0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1LF1RB_0RF0RG_---1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_18 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1RA0LA_1RA1RG_0LC1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1LA0RA_1LA1LG_0RC1RC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_19 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0RC0RG_1RG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0LC0LG_1LG0RB_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_20 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LD_0LC1RE_0RA0LG_1LF0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RD_0RC1LE_0LA0RG_1RF0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2872_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LA_1RB1RG_1LC0LA_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RA_1LB1LG_1RC0RA_1LE1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_1RC0LE_1LA1RE_1LD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_1LC0RE_1RA1LE_1RD1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_23 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_0RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_0LG0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2872_24 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LC_1LE1LD_1RA1RB_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD0RC_1RE1RD_1LA1LB_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
