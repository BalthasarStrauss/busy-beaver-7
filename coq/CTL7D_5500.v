(* CTL7D_5500.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5500) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LD1RB_1LF1RE_---1LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD0RG_1RD1LB_1RF1LE_---1RC_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LA_1LA1RE_1LF1RC_0LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RA_1RA1LE_1RF1LC_0RA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_02 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LF1LD_1RE---_1LA0RB_1LE0LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RF1RD_1LE---_1RA0LB_1RE0RG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF1LD_1LA---_1LB1RB_0RG1LB_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF1RD_1RA---_1RB1LB_0LG1RB_0LG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_04 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LG0LD_1RA0RE_1LF0RD_1LB---_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RG0RD_1LA0LE_1RF0LD_1RB---_0RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_05 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1RG_1LE0LA_0LD0LF_0RC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD1LG_1RE0RA_0RD0RF_0LC0RB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_06 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_1LE1LF_0RD---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0LA1RD_1RE1RF_0LD---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_07 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA1RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_08 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LG_1LE0LF_0RC0LF_1LA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RG_1RE0RF_0LC0RF_1RA1RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RB_0LD1RA_1LF1RG_0LE0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LB_0RD1LA_1RF1LG_0RE0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5500_10 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD0LE_1LA0RF_1LC0LG_0RD---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD0RE_1RA0LF_1RC0RG_0LD---_1RG0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_11 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE0RD_0LF1LA_1RB0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RE_1RE0LD_0RF1RA_1LB0LG_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1LD_1LE0LG_0RA1LF_1RD0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1RD_1RE0RG_0LA1RF_1LD0RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_13 : ~halts (TM_from_str "1RB0LC_1LA0LA_0RD1LA_1LC1RE_1RF1RD_1RG---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_0LD1RA_1RC1LE_1LF1LD_1LG---_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_0RD0RB_1LC1RE_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RF_0LD0LB_1RC1LE_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_17 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD0LB_0RE---_0RB0RF_1RG1LD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD0RB_0LE---_0LB0LF_1LG1RD_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5500_18 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RG_0LB1RF_0RD---_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE0LG_0RB1LF_0LD---_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_19 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_0RE1LC_0RB1RB_1LF0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RG_0LE1RC_0LB1LB_1RF0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_20 : ~halts (TM_from_str "1RB0LC_1LC---_0RF1LD_1RE0LG_1LC0RF_1RA1RF_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LF1RD_1LE0RG_1RC0LF_1LA1LF_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LB1LF_1LF0RG_0RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RB1RF_1RF0LG_0LB1RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_22 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RF0RD_1RF1RE_1LF0LE_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_0LF0LD_1LF1LE_1RF0RE_1LA0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_23 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RC1LD_0LE1LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LC1RD_0RE1RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5500_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RB1LD_0LE1LA_0LF---_0RF1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LB1RD_0RE1RA_0RF---_0LF1LG_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
