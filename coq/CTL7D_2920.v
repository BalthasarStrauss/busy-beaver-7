(* CTL7D_2920.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2920) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0LE0LD_1RF0LC_1LB1RE_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0RE0RD_1LF0RC_1RB1LE_1LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_01 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RF_1LE0LG_0RD1LC_1RG0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LF_1RE0RG_0LD1RC_1LG0RD_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RE_1LE0LD_0LF0RG_1RA0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LE_1RE0RD_0RF0LG_1LA0RF_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_03 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RA_0RE1RD_1RF0LF_1LE0LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LA_0LE1LD_1LF0RF_1RE0RG_0RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_04 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RD_0LE1LD_1RA0LF_1LG1LC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LD_0RE1RD_1LA0RF_1RG1RC_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_05 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_1LE0LD_1RC0LD_0RG1LC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LA_1RE0RD_1LC0RD_0LG1RC_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2920_06 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RF_1LF1LE_0LD1LD_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LF_1RF1RE_0RD1RD_1RA0RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1LE1LB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1RE1RB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_1LE1RA_1LF0LE_1LB1LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_1RE1LA_1RF0RE_1RB1RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_09 : ~halts (TM_from_str "1RB---_1RC1LE_1LC0LD_0LE0LD_1RE0RF_1RA0RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RC0RD_0RE0RD_1LE0LF_1LA0LG_1LB0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_10 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RC_0LE0LD_0RB1LF_1LA0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LC_0RE0RD_0LB1RF_1RA0LB_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_11 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1LE_1LG0LC_1RF0RD_0RB1RE_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1RE_1RG0RC_1LF0LD_0LB1LE_0LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_12 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RC_1LF1LE_1LG0LD_1RB1LD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LC_1RF1RE_1RG0RD_1LB1RD_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_13 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RG0LD_0RC0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LG0RD_0LC0RB_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RG0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LG0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_15 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LA1LE_1LF0RE_1LG0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RA1RE_1RF0LE_1RG0LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_16 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_0LE0RE_1RF1LG_0RC0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1LD1RC_0RE0LE_1LF1RG_0LC0LA_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_17 : ~halts (TM_from_str "1RB0LA_0LC0LB_0LE1LD_1LB0RG_1RE0RF_0RA1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RB_0RE1RD_1RB0LG_1LE0LF_0LA1LC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_18 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LD_1RE1LD_0RF1LC_0RG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RD_1LE1RD_0LF1RC_0LG1RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_19 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_1LE0LE_1RB0LD_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LF_1RE0RE_1LB0RD_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_20 : ~halts (TM_from_str "1RB0LA_0RC1LE_1RD0LA_1LB0RB_0LF0LB_1LG0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1LD0RA_1RB0LB_0RF0RB_1RG0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD1RE_1RE---_1LF0LB_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD1LE_1LE---_1RF0RB_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2920_22 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RA0RE_0RF0RC_1RA1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RC1RA_1LA0LE_0LF0LC_1LA1LG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_23 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LD0LB_1RE0LG_0RF---_1RA0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0RD0RB_1LE0RG_0LF---_1LA0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2920_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_1RE---_1RF1RE_0RG1RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_1LE---_1LF1LE_0LG1LE_1LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
