(* CTL7D_610.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 610) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_00 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD---_1RE0LB_1LF0RG_1RE1LA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD---_1LE0RB_1RF0LG_1LE1RA_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RC_1RE0LG_1RF---_1LA0LF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LC_1LE0RG_1LF---_1RA0RF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_02 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LA_1LE1LB_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD0RA_1RE1RB_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD1RD_1RE0RG_0LA0RA_1LA1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD1LD_1LE0LG_0RA0LA_1RA1RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1LE_1RE0RF_0RA0LA_0RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1RE_1LE0LF_0LA0RA_0LG1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RE_1LD0LA_0RG1RD_1LA---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0LE_1RD0RA_0LG1LD_1RA---_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_0LE0LF_0LA1RC_1LA0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_0RE0RF_0RA1LC_1RA0RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LF_1LE1LD_0RA1RA_1RE0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RF_1RE1RD_0LA1LA_1LE0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_08 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD0RA_1LB1LG_1LA0LA_0RE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD0LA_1RB1RG_1RA0RA_0LE0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_09 : ~halts (TM_from_str "1RB0LF_1LC0LC_0RD1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_0LD1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_610_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1RB_0RA1LE_0LA0LG_0LD1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1LB_0LA1RE_0RA0RG_0RD1RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LF1LD_1LE0LC_1RC---_1RG0LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RF1RD_1RE0RC_1LC---_1LG0RB_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_12 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0RG_1RA---_1LC0LA_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0LG_1LA---_1RC0RA_0RE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1RF0RA_0LC1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1LF0LA_0RC1RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB1LD_1LB0LD_0RA1LA_1LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB1RD_1RB0RD_0LA1RA_1RG1RB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA---_0RB1LA_1LG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RB_1RA---_0LB1RA_1RG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LF0RD_---1RE_0RB0RA_1LG0LB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RF0LD_---1LE_0LB0LA_1RG0RB_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1LA1LB_1RE0RA_1RC---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG1RD_1RA1RB_1LE0LA_1LC---_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_19 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_0LE0LA_1RE1LA_1RB0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_0RE0RA_1LE1RA_1LB0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_20 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_1RE0LA_0RA---_0RC0RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_1LE0RA_0LA---_0LC0LG_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_21 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LG1LD_0LE0RB_0RA1RE_1LA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RG1RD_0RE0LB_0LA1LE_1RA1LD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_22 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RD0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_23 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_0LE0RB_1LA1LE_1LG0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_0RE0LB_1RA1RE_1RG0RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_610_24 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_0LA1LF_1RC0LA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_0RA1RF_1LC0RA_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
