(* CTL7D_6875.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6875) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_00 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RG1LA_0RF1RE_1LB1LE_0LB1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LG1RA_0LF1LE_1RB1RE_0RB1LC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_01 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RE0LD_1RA0RF_1RD0LG_1LB1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LE0RD_1LA0LF_1LD0RG_1RB1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_02 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LD1RA_1LF0LE_1RF0LA_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RD1LA_1RF0RE_1LF0RA_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1LB_0RA0LE_---1LF_1LG1RC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD1RB_0LA0RE_---1RF_1RG1LC_1LA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_0RB0LF_0LE1RA_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_0LB0RF_0RE1LA_1LG0RA_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_0RB0LF_1RB1RA_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_0LB0RF_1LB1LA_1LG0RA_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LG1LD_0RB0LF_1RB1RA_---0LA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RG1RD_0LB0RF_1LB1LA_---0RA_1LA0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_07 : ~halts (TM_from_str "1RB0RB_1RC0LA_1LD0RE_1RA1LC_0RG0RF_0LG1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_1RD0LE_1LA1RC_0LG0LF_0RG1RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6875_08 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD1LC_0RE0LC_0RG1RF_1RE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD1RC_0LE0RC_0LG1LF_1LE0LA_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_09 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LC1LA_1RE1RA_0RF---_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RC1RA_1LE1LA_0LF---_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_10 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD0RA_0LE0LC_1LF0LG_1RF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LB_1RD0LA_0RE0RC_1RF0RG_1LF1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_11 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0LE0LC_1LF0LG_1RF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD0LA_0RE0RC_1RF0RG_1LF1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_12 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1LA_1LC0RE_---0RF_0RC0LC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1RA_1RC0LE_---0LF_0LC0RC_1LD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6875_13 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD0RG_1LE0RA_0LF0LD_1RA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD0LG_1RE0LA_0RF0RD_1LA0RD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_14 : ~halts (TM_from_str "1RB0RC_0RC0LD_0RD1RD_1RE1RA_1LF0RG_0LB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_0LD1LD_1LE1LA_1RF0LG_0RB0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_15 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1RF_0RE0LE_1LE1LA_---0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1LF_0LE0RE_1RE1RA_---0RG_1LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_16 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RD0LD_1LC0RB_---1LF_0RC0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LD0RD_1RC0LB_---1RF_0LC0LG_1LA1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_17 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE---_0LB1RE_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE---_0RB1LE_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_18 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE1LA_0LB0RD_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE1RA_0RB0LD_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_19 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE1RE_0LB1RD_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE1LE_0RB1LD_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_20 : ~halts (TM_from_str "1RB0RC_1LC---_0RE1LD_0LC1LD_1RA1RF_0RE1RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LE1RD_0RC1RD_1LA1LF_0LE1LG_1LC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6875_21 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD0LB_1RE1RG_1RF0RA_0LE0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD0RB_1LE1LG_1LF0LA_0RE0LD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_22 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1LD_1RA1RB_---0RF_0RG0LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD1RD_1LA1LB_---0LF_0LG0RG_1RG1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_23 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RA_1LE1RE_0RF0LG_1LD0LA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0RD1LA_1RE1LE_0LF0RG_1RD0RA_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6875_24 : ~halts (TM_from_str "1RB0RC_1RC0RA_0LD0RD_0RA1LE_1LG0LF_1LC0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0RD0LD_0LA1RE_1RG0RF_1RC0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
