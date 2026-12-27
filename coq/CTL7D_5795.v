(* CTL7D_5795.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5795) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_00 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD0RB_1RE0RF_1LD---_1LF1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_0LD0LB_1LE0LF_1RD---_1RF1RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_01 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0RF_1LE---_0LE1RA_0RD0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD0LF_1RE---_0RE1LA_0LD0RG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_02 : ~halts (TM_from_str "1RB0RC_1LB1LA_1RE1RD_1LF1RC_1LA---_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RA_1LE1LD_1RF1LC_1RA---_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RC0RD_1LE1RD_1LF1LB_1RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LC0LD_1RE1LD_1RF1RB_1LA1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LB0LE_1RB1RF_0RG0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0LA0RD_0RB0RE_1LB1LF_0LG0LF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RD1RD_0LE1RC_1LF0RG_1LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0LD1LD_0RE1LC_1RF0LG_1RA0RF_1RE---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_06 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RG_1LE0RC_1LD0LF_0LF1RB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LG_1RE0LC_1RD0RF_0RF1LB_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_07 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RC_1LE1LG_0LE1RA_1LG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_0LD0LC_1RE1RG_0RE1LA_1RG1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1LE0RE_0LB1RB_1LB0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_0LD1RG_1RE0LE_0RB1LB_1RB0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_09 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD1RE_0LA1RA_1LB1RF_---0LD_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RG_1RD1LE_0RA1LA_1RB1LF_---0RD_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_10 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0RD_1LE0RA_1LF0RA_0LD1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD0LD_1RE0LA_1RF0LA_0RD1RG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_11 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LG1LD_1LE0LD_0RF0RG_1RB1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_0RG1RD_1RE0RD_0LF0LG_1LB1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_12 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD0LE_1LC1RF_1LA1LG_0RB0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD0RE_1RC1LF_1RA1RG_0LB0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_13 : ~halts (TM_from_str "1RB0RD_0RC1LA_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_14 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_0RF0RG_0RB1LD_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_0LF0LG_0LB1RD_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_15 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LF0RA_1LE1RA_1LB1LG_1RC0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1RF0LA_1RE1LA_1RB1RG_1LC0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_16 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA1LB_---1RE_0LF1RF_0LF1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA1RB_---1LE_0RF1LF_0RF1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_17 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LD1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RD1RD_0LA1RE_0RF1RC_0RG1RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5795_18 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_0RB0LG_1RF0LB_1RC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_0LB0RG_1LF0RB_1LC0LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_1LE1RA_---0RB_1RG1RB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LD0RC_1RE1LA_---0LB_1LG1LB_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_20 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF1RE_0RB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF1LE_0LB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_21 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1RE0LC_1LF0LG_0RA0LE_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LG_1LE0RC_1RF0RG_0LA0RE_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_22 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LA1RE_1LB1LE_0RF0RB_1RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RA1LE_1RB1RE_0LF0LB_1LD1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_23 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LD---_1LE1RD_0RA1LF_0LC1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RD---_1RE1LD_0LA1RF_0RC1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5795_24 : ~halts (TM_from_str "1RB0RD_1RC0RF_0LA---_1LE0RG_0LE1RA_1LF0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_0RA---_1RE0LG_0RE1LA_1RF0LD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
