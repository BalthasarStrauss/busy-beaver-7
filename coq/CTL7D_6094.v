(* CTL7D_6094.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6094) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_00 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RE0LD_---1LC_1LG0RF_0RG1RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LE0RD_---1RC_1RG0LF_0LG1LF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_01 : ~halts (TM_from_str "1RB0RG_1LC---_0RF1LD_0LE1LC_1RF1LD_1RA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LF1RD_0RE1RC_1LF1RD_1LA0LG_1LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_02 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1RD_0RA1RC_0LF1LE_0RD0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE1LD_0LA1LC_0RF1RE_0LD0RG_1RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_03 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1LB_0RE1LD_1RA0RF_1RC1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD1RB_0LE1RD_1LA0LF_1LC1LF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RD1RB_0RE---_1RF0LE_1LG0LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LD1LB_0LE---_1LF0RE_1RG0RF_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6094_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1LD_0LB0LD_1RF---_1RA1RB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1RD_0RB0RD_1LF---_1LA1LB_0RE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_06 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_1LB0LD_0RB---_1RB0RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_1RB0RD_0LB---_1LB0LA_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_0RE0LF_1LF0LC_1LG1LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_0LE0RF_1RF0RC_1RG1RE_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_0RE0RC_0LB---_1LG0LE_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_0LE0LC_0RB---_1RG0RE_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1RD1LE_1LB0LC_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_1LD1RE_1RB0RC_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_11 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LA_0LC1LE_1RF0LE_1LC0RF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RA_0RC1RE_1LF0RE_1RC0LF_0LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD1RA_0RE1LE_0LF0LA_1LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD1LA_0LE1RE_0RF0RA_1RD0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_0LE0LC_1RA1RG_1RE0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_0RE0RC_1LA1LG_1LE0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_---1RD_1RE0LF_1RB0RG_0RC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---1LD_1LE0RF_1LB0LG_0LC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_15 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RB0LD_0LE0LC_1LF1LD_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_0LB0RD_0RE0RC_1RF1RD_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF0LD_0LE0LC_1LB1LD_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF0RD_0RE0RC_1RB1RD_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_0RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_0LG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_18 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_1LB0LC_1RA1RE_---1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RE0RD_1RB0RC_1LA1LE_---1LG_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_19 : ~halts (TM_from_str "1RB1LA_1LC1LD_---0RB_1LE0LE_0RF1LB_0RG1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_---0LB_1RE0RE_0LF1RB_0LG1LG_1RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_20 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LE0RA_0RE0RD_1LF0RG_0LB1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RE0LA_0LE0LD_1RF0LG_0RB1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_21 : ~halts (TM_from_str "1RB1LA_1RC1LB_0RD0RC_1LE0RF_0LE0RB_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_0LD0LC_1RE0LF_0RE0LB_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_22 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1RF_0RE0LD_0RB0LF_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD1LF_0LE0RD_0LB0RF_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_23 : ~halts (TM_from_str "1RB1LB_0LB1RC_1LB0RD_0RE0RC_1RF0LG_0RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1LC_1RB0LD_0LE0LC_1LF0RG_0LG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6094_24 : ~halts (TM_from_str "1RB1LB_0LB1RC_1RD---_1RE0RE_0RF0RG_1LF0RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1LC_1LD---_1LE0LE_0LF0LG_1RF0LA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
