(* CTL7D_1034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1034) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_00 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RA_1LE---_1RG1LB_0LG0LD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0LA_1RE---_1LG1RB_0RG0RD_1RB0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_01 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LA---_1LE1LF_0LF0RF_1RG0LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LD_1RA---_1RE1RF_0RF0LF_1LG0RD_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_02 : ~halts (TM_from_str "1RB0RC_0LA1RF_1LD1LG_0LE1LD_1RF0LF_1RC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LF_1RD1RG_0RE1RD_1LF0RF_1LC0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_03 : ~halts (TM_from_str "1RB0RC_0LC---_1LE0LD_0RC0RF_0LF1LD_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RE0RD_0LC0LF_0RF1RD_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_04 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1LC_1RG0LE_1RC1LF_1RA1LE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1RC_1LG0RE_1LC1RF_1LA1RE_0LF0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_05 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RA1RD_1LB0RG_1LF0RG_0RE0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RE_1LA1LD_1RB0LG_1RF0LG_0LE0RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_06 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RF0LD_1LE---_1LA0LG_0RG0RB_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LF0RD_1RE---_1RA0RG_0LG0LB_1RE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_07 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD0LE_1LA0LB_1LD0RA_1RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD0RE_1RA0RB_1RD0LA_1LE0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_08 : ~halts (TM_from_str "1RB0RC_0RC0RF_1RD---_1RE1LB_1LF0LA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1LD---_1LE1RB_1RF0RA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_09 : ~halts (TM_from_str "1RB0RC_0RC1LB_1LD1RG_1LE1LE_1LF0LD_0LA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RB_1RD1LG_1RE1RE_1RF0RD_0RA1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_10 : ~halts (TM_from_str "1RB0RC_0RC1RC_1RD1LC_1RE1LF_1LB0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1LD1RC_1LE1RF_1RB0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_11 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RD_0LE0LE_1RF0LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0LD_0RE0RE_1LF0RF_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1034_12 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RC1LD_1LB1RF_1LG0LC_1LE0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LC1RD_1RB1LF_1RG0RC_1RE0LD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_13 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RG1LA_1LE1RA_1LF1LA_1RG0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1LG1RA_1RE1LA_1RF1RA_1LG0RE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_14 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_15 : ~halts (TM_from_str "1RB0RC_1LB0RC_---1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_---1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_16 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RF0LD_1LE0RG_1LC0LB_---1RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_0LF0RD_1RE0LG_1RC0RB_---1LA_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_17 : ~halts (TM_from_str "1RB0RC_1LC0LE_---1RD_1RF1LB_1RD0LD_1LG1LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_---1LD_1LF1RB_1LD0RD_1RG1RA_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_18 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RG0LD_1RE1LF_1RD1LE_1RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LG0RD_1LE1RF_1LD1RE_1LA0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_19 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD1LB_1RE0RB_---0RF_0RA0RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1RD1RB_1LE0LB_---0LF_0LA0LG_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_20 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1LC_1LF0LE_1RB1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1RC_1RF0RE_1LB1RG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1034_21 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LB_1LE1RA_0LF0LG_0LB1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RB_1RE1LA_0RF0RG_0RB1RD_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1034_22 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RG1LD_1LE1RB_1RA0LF_1LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LG1RD_1RE1LB_1LA0RF_1RA0RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_23 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_1RG1LE_---0LF_1RA0LD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_1LG1RE_---0RF_1LA0RD_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1034_24 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LD1RA_1RE0LG_---0RF_1LC1RF_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1RD1LA_1LE0RG_---0LF_1RC1LF_1LD1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
