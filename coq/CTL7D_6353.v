(* CTL7D_6353.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6353) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_00 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RC_0RE0LF_1LB1RF_1LF0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_0LD0LC_0LE0RF_1RB1LF_1RF0RG_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_01 : ~halts (TM_from_str "1RB---_0LC0LA_1RE0LD_0LE0RF_0RF1LB_1RG0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1LE0RD_0RE0LF_0LF1RB_1LG0LB_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_02 : ~halts (TM_from_str "1RB---_0LC0RA_1LD1RD_0RB0LE_1LF1LA_0RE0LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1RD1LD_0LB0RE_1RF1RA_0LE0RG_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_03 : ~halts (TM_from_str "1RB---_0LC0RG_0RG0LD_0LE1RE_0RF1LB_1LA1RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LG0RD_0RE1LE_0LF1RB_1RA1LA_1RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LE1RC_1LB1LF_1RD0RB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RE1LC_1RB1RF_1LD0LB_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_05 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LC_1RE0LB_1LB1RG_1RG1LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RC_1LE0RB_1RB1LG_1LG1RD_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_06 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0LE_1LE0LF_0RB0LF_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0RE_1RE0RF_0LB0RF_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_07 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE1LF_0LE1RB_1LA0LE_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE1RF_0RE1LB_1RA0RE_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_08 : ~halts (TM_from_str "1RB---_0RC1RF_1LC0LD_1LE0LC_1RB0RG_0LG1RE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RC0RD_1RE0RC_1LB0LG_0RG1LE_0LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_09 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0RE_0RE0LF_1RC0RF_1LG0LA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD0LE_0LE0RF_1LC0LF_1RG0RA_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LF0LD_0RE1RA_1RD0RA_1LG0RF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RF0RD_0LE1LA_1LD0LA_1RG0LF_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_11 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LD0LE_0LE1RA_0RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1RD0RE_0RE1LA_0LG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LG_0RE0RB_1RF1LC_1LF0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RG_0LE0LB_1LF1RC_1RF0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_0RC0LE_0RD0LD_0LG1LF_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_0LC0RE_0LD0RD_0RG1RF_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LC0LD_0LD1RA_0RF0RE_1RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RC0RD_0RD1LA_0LF0LE_1LG0RC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_15 : ~halts (TM_from_str "1RB0LA_0RC1LD_0RD0RC_0RE1LA_1LF1RF_0LF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_0LD0LC_0LE1RA_1RF1LF_0RF0LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_16 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD0RF_---1LE_1RG0RA_0RB0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD0LF_---1RE_1LG0LA_0LB0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_17 : ~halts (TM_from_str "1RB0LB_0RC1RC_0RD1LF_1LE0LA_0LF---_0RB0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_0LD1RF_1RE0RA_0RF---_0LB0RG_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_18 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LF_0RB0LF_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RF_0LB0RF_1RA1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6353_19 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1RF_0LE0LD_0RB1LD_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1LF_0RE0RD_0LB1RD_0LA1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LE_0RE1LB_1LG1RF_1LE1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD0RE_0LE1RB_1RG1LF_1RE1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_21 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LF_0RE1RC_1LB0RF_0RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RF_0LE1LC_1RB0LF_0LG1RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_22 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD0LA_0LE0LE_0RF1RG_0RE---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD0RA_0RE0RE_0LF1LG_0LE---_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_23 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD0LA_0LE0LF_0LF---_0RF1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD0RA_0RE0RF_0RF---_0LF1LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6353_24 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_0LD1RA_1LE0RF_0RG1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA---_0RD1LA_1RE0LF_0LG1RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
