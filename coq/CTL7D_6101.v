(* CTL7D_6101.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD---_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD---_1RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1LG1RE_0RA0RC_0RD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1RG1LE_0LA0LC_0LD0RB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LD0LB_1RE0RD_1RA1RF_1LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RD0RB_1LE0LD_1LA1LF_1RG0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0RF1LE_0LF0RD_0RB0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_0LF1RE_0RF0LD_0LB0RG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6101_04 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1LC_0RE0LC_1LD0RB_0RG1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD1RC_0LE0RC_1RD0LB_0LG1RE_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_05 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RF1LD_1LE1LB_0LF0LD_0RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_0LF1RD_1RE1RB_0RF0RD_0LG---_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_06 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LE_1RE0RG_1LC0LF_1LB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RE_1LE0LG_1RC0RF_1RB0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_07 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD0LG_1LE1RD_---1LF_0RA0LB_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD0RG_1RE1LD_---1RF_0LA0RB_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_08 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD1LC_0RE1RG_0RF1RG_---1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD1RC_0LE1LG_0LF1LG_---1LE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6101_09 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LA0LD_1RE1LE_1RD0LB_0LE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RA0RD_1LE1RE_1LD0RB_0RE0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_1LE1LG_0LC0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_1RE1RG_0RC0RE_0LG1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RB0LD_0LE0LG_0LF0LE_0RC1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LB0RD_0RE0RG_0RF0RE_0LC1LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_12 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LE1RD_0LB0RC_1LF0RA_0RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RE1LD_0RB0LC_1RF0LA_0LG0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_13 : ~halts (TM_from_str "1RB1RG_1LC1LA_---1LD_0LE0LD_1LF0RG_0RE0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---1RD_0RE0RD_1RF0LG_0LE0RC_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_14 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LD0RB_1RA1LE_1LF0RA_0RG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1RD0LB_1LA1RE_1RF0LA_0LG0RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_15 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0LF_1LE0RF_0LB1LB_---0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD0RF_1RE0LF_0RB1RB_---0LG_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_16 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RE_0RG0LC_1LB0LF_1LC0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1LE_0LG0RC_1RB0RF_1RC0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6101_17 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0LC_0RE1LC_---0RF_1LG1RF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0RC_0LE1RC_---0LF_1RG1LF_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
