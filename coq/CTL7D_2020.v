(* CTL7D_2020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2020) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_0RD0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_0LD0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_01 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_1RF1RA_0RG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_1LF1LA_0LG1RF_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_02 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LA0LB_---0RE_1LB1RF_1LB1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RA0RB_---0LE_1RB1LF_1RB1LG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LC_0RE0RG_0RF1RE_1RA1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RC_0LE0LG_0LF1LE_1LA1RC_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2020_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_---1RA_1LE1RG_0LA1LB_1LE0LE_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_---1LA_1RE1LG_0RA1RB_1RE0RE_0LD1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_05 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LD0LC_1RE0RB_0RA---_1RF1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RD0RC_1LE0LB_0LA---_1LF1LG_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_06 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LE1LD_0LB0LA_1RF1RC_0LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1RE1RD_0RB0RA_1LF1LC_0RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_07 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LE1LD_0RE0LC_1RF0LF_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RE1RD_0LE0RC_1LF0RF_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_08 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RD0LC_1LE0RB_---0LF_0LB0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LD0RC_1RE0LB_---0RF_0RB0RG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0LC_0LE0LG_1RE0RF_1RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0RC_0RE0RG_1LE0LF_1LA---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_10 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RG1LC_0LA0LC_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LE_1LG1RC_0RA0RC_1LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_11 : ~halts (TM_from_str "1RB1RD_1RC0LE_1RD1RB_0RE1LF_0LF1RG_1LB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1LD1LB_0LE1RF_0RF1LG_1RB0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_12 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RA_1RE0LD_1RF---_1LB0RB_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1LA_1LE0RD_1LF---_1RB0LB_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_13 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1LG_1LC0LE_1RF1LE_---0RA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA1RG_1RC0RE_1LF1RE_---0LA_0RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RB_---1LE_0LG1LF_1LA0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LB_---1RE_0RG1RF_1RA0RG_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_15 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA---_0RE0LB_1RF1RG_1LA1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_0RA---_0LE0RB_1LF1LG_1RA1RF_0LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_16 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RA_1RG0LE_0RF1LB_---0LC_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LA_1LG0RE_0LF1RB_---0RC_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_17 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD0RA_1LE1LF_1LC0LG_---0LD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0LD0LA_1RE1RF_1RC0RG_---0RD_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_18 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RG1LD_1RE0LB_1LF0RD_0RA1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_1LG1RD_1LE0RB_1RF0LD_0LA1RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_19 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LE1RD_1LE---_0RG0LF_1LB0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1RE1LD_1RE---_0LG0RF_1RB0RA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_20 : ~halts (TM_from_str "1RB1RE_0LC1LE_0RF0RD_0LE0LF_1LB0RA_1RC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_0LF0LD_0RE0RF_1RB0LA_1LC0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_21 : ~halts (TM_from_str "1RB1RE_0LC1RB_0LD1LC_1RE0LE_1RF0LG_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LB_0RD1RC_1LE0RE_1LF0RG_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_22 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0LA_1LE0RC_1LB1LE_1LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD0RA_1RE0LC_1RB1RE_1RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_23 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_1LA1LD_0RF0LF_1LD0LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_1RA1RD_0LF0RF_1RD0RE_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2020_24 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0LF_1LB1LD_0RG1LC_0RA1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0RF_1RB1RD_0LG1RC_0LA1RD_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
