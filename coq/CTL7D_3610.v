(* CTL7D_3610.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3610) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LG0RD_0RE---_1RF0LC_0RB0RA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RG0LD_0LE---_1LF0RC_0LB0LA_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_01 : ~halts (TM_from_str "1RB0LC_0LC0RF_0LF0LD_1RE1LF_1RA---_1RG0LA_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_0RF0RD_1LE1RF_1LA---_1LG0RA_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_02 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_1RE1LA_1LF0LF_1RD0RG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_1LE1RA_1RF0RF_1LD0LG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_03 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RF_1RE1LA_1LC0LG_0LG1LE_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0LF_1LE1RA_1RC0RG_0RG1RE_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_04 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LC_0RE0LF_1LF0LB_1LG0LA_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RC_0LE0RF_1RF0RB_1RG0RA_1LD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_05 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE1LC_1RG0LF_1LD---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD0LG_1RE1RC_1LG0RF_1RD---_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_0RG1RA_0LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_0LG1LA_0RD1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3610_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1RE_0LA0LD_1RA1RC_0RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1LE_0RA0RD_1LA1LC_0LD0LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_08 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1RG_1LE0LA_1LF0LE_1RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1LG_1RE0RA_1RF0RE_1LB1RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RF_0LE0LD_1RE1LC_1LA0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1LF_0RE0RD_1LE1RC_1RA0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_10 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD0LG_0RE1RF_1LC1RE_1LE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD0RG_0LE1LF_1RC1LE_1RE---_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0LE0LC_1RG1RF_0RE0RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0RE0RC_1LG1LF_0LE0LG_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_12 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LD_1RE1LG_1LF0LB_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RD_1LE1RG_1RF0RB_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_13 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LF_0RE---_1RG1RA_0LA0RC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RF_0LE---_1LG1LA_0RA0LC_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RB0RE_0LA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LB0LE_0RA1LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_15 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE0LG_1LA1RD_1RD1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE0RG_1RA1LD_1LD1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_16 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1RF_0RG1RB_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1LF_0LG1LB_0RB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE1RG_1RF1RB_1RB1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE1LG_1LF1LB_1LB1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_18 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0LG_0RF0LF_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0RG_0LF0RF_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0RA_0RF0LD_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0LA_0LF0RD_1LG0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1LA0RA_1LB1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RC_1RA0LA_1RB1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LD_1RB1LC_1RF0RG_1RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RD_1LB1RC_1LF0LG_1LB0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_22 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LG_1RE1LD_1LE1LB_0LD0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RG_1LE1RD_1RE1RB_0RD0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_23 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RE_1RA0LA_0RA---_0RG1RC_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1LE_1LA0RA_0LA---_0LG1LC_0RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3610_24 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LE_1LC---_1RC1LA_1RE0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RE_1RC---_1LC1RA_1LE0LG_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
