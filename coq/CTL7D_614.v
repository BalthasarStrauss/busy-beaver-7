(* CTL7D_614.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 614) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD0RA_1LA---_0LF1RB_1LG0LD_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD0LA_1RA---_0RF1LB_1RG0RD_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LB1RD_1RE0RD_0LB0LE_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RB1LD_1LE0LD_0RB0RE_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LE_1RE0RD_0LB0LC_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RE_1LE0LD_0RB0RC_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_03 : ~halts (TM_from_str "1RB0RB_1LC---_0RG0LD_1LE0LA_0LF0RF_1LG1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0LG0RD_1RE0RA_0RF0LF_1RG1LB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_04 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RD0LB_1LA1RE_0RF0LB_0LG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LD0RB_1RA1LE_0LF0RB_0RG1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA1RD_1RC1LE_---1LA_0LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA1LD_1LC1RE_---1RA_0RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_06 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LA0LD_1RE0LE_0RF1LA_1LC1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RA0RD_1LE0RE_0LF1RA_1RC1LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_07 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LC_0RE0LB_1RF1RC_0RA1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RC_0LE0RB_1LF1LC_0LA1LD_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_08 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LC_1RD0RE_1LF1RA_1LB---_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RC_1LD0LE_1RF1LA_1RB---_1RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD1LB_0LE1LF_1RF0LC_0RA---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD1RB_0RE1RF_1LF0RC_0LA---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_10 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LE0LD_0LB0LC_1RF1RA_1RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RE0RD_0RB0RC_1LF1LA_1LE1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_11 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1LG0LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1RG0RD_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_614_12 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LC0LD_1RE0LF_0RA0RG_0LA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RC0RD_1LE0RF_0LA0LG_0RA0LF_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1LE1RF_0RB1LG_1RE0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1RE1LF_0LB1RG_1LE0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_1RE1LA_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_1LE1RA_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE1LD_1LB0LG_---0RC_0RG1RA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE1RD_1RB0RG_---0LC_0LG1LA_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_16 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA---_0LE1LD_1RF0LF_1RG1LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RA---_0RE1RD_1LF0RF_1LG1RB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_17 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1RA1LF_0LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1LA1RF_0RG0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_18 : ~halts (TM_from_str "1RB0RB_1RC1LC_0LD1RG_1LA1RE_1LF1LE_1LD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RC_0RD1LG_1RA1LE_1RF1RE_1RD0RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_19 : ~halts (TM_from_str "1RB0RB_1RC1LC_1LD1RC_0LG0LE_0LD0RF_1RA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RC_1RD1LC_0RG0RE_0RD0LF_1LA---_1LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_20 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LA1LC_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RD_1RA1RC_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_614_21 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_1RE0LC_1RA1RF_0RD1RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RC_1LE0RC_1LA1LF_0LD1LG_0RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_22 : ~halts (TM_from_str "1RB0RC_0LC1LA_0RD1LB_0RE1RE_1LF1RD_1RC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RA_0LD1RB_0LE1LE_1RF1LD_1LC0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_23 : ~halts (TM_from_str "1RB0RC_0LC1LG_1LD1RC_1LE1RA_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RG_1RD1LC_1RE1LA_0RA1RF_0RD0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_614_24 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LG1LD_1RE1LF_0RA1RA_---0LC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RG1RD_1LE1RF_0LA1LA_---0RC_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
