(* CTL7D_6080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6080) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_00 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE0RE_0LF1RF_0RB0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD---_1RE0LE_0RF1LF_0LB0RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1LC1LF_0LE1RA_0RG0RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1RC1RF_0RE1LA_0LG0LF_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1LC1LF_0LE1RA_0RG0RF_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1RC1RF_0RE1LA_0LG0LF_1RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_03 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1LF_1LD0LE_1LA---_0RB1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1RF_1RD0RE_1RA---_0LB1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD1RF_1RE0RG_1LF0LE_0LB1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_1LD1LF_1LE0LG_1RF0RE_0RB1RE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_05 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD0RA_1LD0LE_1LF---_0RB1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RA_0RD0LA_1RD0RE_1RF---_0LB1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_06 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_0RD1LE_0RB0RD_1LG---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_0LD1RE_0LB0LD_1RG---_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_07 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0RE_1RA0LE_0RA0LF_1LG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_1RD0LE_1LA0RE_0LA0RF_1RG1RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_08 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LF0LB_1RE---_0RF0RG_1LC1LD_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LD_1RF0RB_1LE---_0LF0LG_1RC1RD_0LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_09 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD0RA_0RF0LE_1LC0RG_---1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD0LA_0LF0RE_1RC0LG_---1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1LB_0LE1LD_0RF1RC_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1RB_0RE1RD_0LF1LC_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF0LD_0LE0LC_1RA1LD_0RG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF0RD_0RE0RC_1LA1RD_0LG---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1RD_0RG1LE_0LD0LF_0LE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1LD_0LG1RE_0RD0RF_0RE0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RF1LD_1LE0LD_1LC0RC_---0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LF1RD_1RE0RD_1RC0LC_---0LB_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_14 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RG0LD_1LE1LF_0RF1LC_---0RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LG0RD_1RE1RF_0LF1RC_---0LC_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_15 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RD_1RE1LE_1LF0LE_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LD_1LE1RE_1RF0RE_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_16 : ~halts (TM_from_str "1RB1RD_0LC0RC_0RA1LC_1LE0RD_1LG1LF_1RD---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_0LA1RC_1RE0LD_1RG1RF_1LD---_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_17 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1RB_1LB0RB_1LF1LA_0LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1LB_1RB0LB_1RF1RA_0RG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_18 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_0RB---_1LF0RG_1LE0RB_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_0LB---_1RF0LG_1RE0LB_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_19 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LC1RA_1LD0RE_0RF0RE_0RB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RC1LA_1RD0LE_0LF0LE_0LB0RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_20 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LD0LC_1RE0RB_0RD1RA_0LG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RD0RC_1LE0LB_0LD1LA_0RG---_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6080_21 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1LC_0RE0LC_1RA0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1RC_0LE0RC_1LA0LF_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_22 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_1LC0RE_1LD0RD_1LG0LA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RF1LD_1RC0LE_1RD0LD_1RG0RA_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_23 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RC1LD_0RB0LF_1RA0LA_1RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1LC1RD_0LB0RF_1LA0RA_1LB0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6080_24 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RE_0LA0RB_0LF1RF_0RD0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LE_0RA0LB_0RF1LF_0LD0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
