(* CTL7D_1462.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1462_00 : ~halts (TM_from_str "1RB1LA_1RC1LG_0RD1RE_0LE1LD_1LF0RF_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_0LD1LE_0RE1RD_1RF0LF_0LG0RA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD0RF_0LF1LA_1RG0RC_1LC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0RD0LF_0RF1RA_1LG0LC_1RC0RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RF_0LA1RA_0RG0LF_1RA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LF_0RA1LA_0LG0RF_1LA0LC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_03 : ~halts (TM_from_str "1RB1LB_0LB1LC_0LD1RA_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1RC_0RD1LA_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_04 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LE1RD_1LA1RA_1RF0LC_---0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RC_1RE1LD_1RA1LA_1LF0RC_---0LG_1LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_05 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1LG_1RE0LB_1LA1RF_0RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1RG_1LE0RB_1RA1LF_0LD1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_06 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD0LA_0LE1RG_1RF1LE_---1RC_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD0RA_0RE1LG_1LF1RE_---1LC_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_07 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LG1LE_0LF1LA_1RB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1LC_0RG1RE_0RF1RA_1LB0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1LC_1RE1LG_1LA0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1RC_1LE1RG_1RA0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_09 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RC_1LE0LD_1LF0RC_1LA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD1LC_1RE0RD_1RF0LC_1RA---_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1462_10 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1RG1RE_1RA0RF_0RA1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1LG1LE_1LA0LF_0LA1LD_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_11 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RB0RE_1RD1RF_1RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LB0LE_1LD1LF_1LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_12 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA1LD_0LB1LD_0RA1RF_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA1RD_0RB1RD_0LA1LF_---0LG_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_13 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RB0LD_1RE0LE_1RB1LD_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LB0RD_1LE0RE_1LB1RD_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0LB_1LA1RE_1RF1RB_0RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0RB_1RA1LE_1LF1LB_0LC0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1462_15 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA1RD_1RE1LE_1RB0RF_---1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA1LD_1LE1RE_1LB0LF_---1LG_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_16 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RA_1RE1RF_0LE1LB_0RG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LA_1LE1LF_0RE1RB_0LG---_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_17 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LB1LE_---1LD_0RG0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RB1RE_---1RD_0LG0RG_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_18 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RA_1RE1LA_1LF---_0LA1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD0LA_1LE1RA_1RF---_0RA1RF_1LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_19 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD1RA_1LE0LD_0LF0LE_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD1LA_1RE0RD_0RF0RE_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_20 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_21 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_0LE0LD_1RE1LA_0RA1RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1LF_0RE0RD_1LE1RA_0LA1LG_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_22 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LF_1RE0LC_0LF0RD_1RB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RF_1LE0RC_0RF0LD_1LB0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_23 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1RB_1RE0LE_0RF1LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1LB_1LE0RE_0LF1RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1462_24 : ~halts (TM_from_str "1RB1LC_0LA1LA_1RD0RB_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_1LD0LB_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
