(* CTL7D_4124.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4124) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_00 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RG_1LE0RF_1RB1LF_0LE0RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LG_1RE0LF_1LB1RF_0RE0LA_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_01 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RF1LB_---1RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LF1RB_---1LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE1LG_1RB0RF_0LC1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE1RG_1LB0LF_0RC1LC_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4124_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_1LE1LG_0LA0LD_1RA---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_1RE1RG_0RA0RD_1LA---_0RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RD_1LE0LF_0LE0LA_1RA1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0LD_1RE0RF_0RE0RA_1LA1LE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_05 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1LC_0RE1RG_1LA---_0LA0LD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1RC_0LE1LG_1RA---_0RA0RD_1RF0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_06 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD1RG_1RE---_0LA0RA_1LA1LF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0LD1LG_1LE---_0RA0LA_1RA1RF_1LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD---_1LB0RE_0LB1RA_0LE1LG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD---_1RB0LE_0RB1LA_0RE1RG_0LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_08 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1RG0RF_0RD1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1LG0LF_0LD1RC_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_09 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1RF_1RC1LE_1LD0LD_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1LF_1LC1RE_1RD0RD_0LG1LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_10 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0LA_1RB0LE_1RF0LD_1RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0RA_1LB0RE_1LF0RD_1LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_11 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_0LE0RF_1LF1LD_0RB1LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD---_0RE0LF_1RF1RD_0LB1RE_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_12 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_1LC0RD_0LG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_1RC0LD_0RG0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA0LA_1RB0RF_1RB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA0RA_1LB0LF_1LB0RG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1RC---_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1LC---_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RB1LD_0RE1LA_1LE1RC_1LC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LB1RD_0LE1RA_1RE1LC_1RC0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LB_1RF0LG_1RB0RE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1RB_1LF0RG_1LB0LE_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD0LB_1LA0RB_1RF0LB_0RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD0RB_1RA0LB_1LF0RB_0LB0RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG1RD_1LE1RD_0RB1LA_1LD0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG1LD_1RE1LD_0LB1RA_1RD0RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_19 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RE1RB_0LB1LB_0RF1RA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1LE1LB_0RB1RB_0LF1LA_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_20 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD1RD_0RB1RE_1LF0RC_1RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1LD1LD_0LB1LE_1RF0LC_1LA0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_21 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_0LE0LD_1RE0RB_---0LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_0RE0RD_1LE0LB_---0RG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_22 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LF1LD_0LE0LA_0LC1RE_0RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RF1RD_0RE0RA_0RC1LE_0LG0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_23 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RA1RD_1RE1LB_1LF1LG_1LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LA1LD_1LE1RB_1RF1RG_1RA0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4124_24 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_1LC0LE_1RG0RF_1RG0LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_1RC0RE_1LG0LF_1LG0RG_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
