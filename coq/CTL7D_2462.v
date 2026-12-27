(* CTL7D_2462.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RD0LC_1LE0RB_---0LF_1LC0LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LD0RC_1RE0LB_---0RF_1RC0RE_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2462_01 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD1RE_1LE1LD_1LA0RC_1LG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD1LE_1RE1RD_1RA0LC_1RG1RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_02 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RE_1RE1LA_0RF1RA_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LE_1LE1RA_0LF1LA_1LB1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1RE1LA_0LC1LE_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1LE1RA_0RC1RE_1LG1LC_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_04 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LB_1RE---_1LF0RF_0RG1LA_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0RD1RB_1LE---_1RF0LF_0LG1RA_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_05 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_1LE---_1RG1LF_0LA1LF_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_1RE---_1LG1RF_0RA1RF_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2462_06 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0LA_1LE1RF_1LC1RE_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0RA_1RE1LF_1RC1LE_1RG0LG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RB_1LE1RD_1LA0LC_0LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LB_1RE1LD_1RA0RC_0RG0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_08 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LA0LE_1RC1RG_---1LF_1LC1LF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RA0RE_1LC1LG_---1RF_1RC1RF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_0RA0RF_1RE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF0RD_1RA1RF_0LA0LF_1LE1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0LC_0RB0LA_1LA1RF_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD0RC_0LB0RA_1RA1LF_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE0LG_1LA0LE_1RB0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE0RG_1RA0RE_1LB0LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LC_1LE0LG_1RB---_0RA1RF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RC_1RE0RG_1LB---_0LA1LF_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LF1LD_1LE0LA_1LF---_1RB0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RF1RD_1RE0RA_1RF---_1LB0LG_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_1RE0LC_1RA1LE_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_1LE0RC_1LA1RE_0LE1LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_15 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0LG_1LE1LD_1RF0LC_0RA0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD0RG_1RE1RD_1LF0RC_0LA0LG_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_16 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RB_1LE1RF_1RF---_0RG1LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LB_1RE1LF_1LF---_0LG1RA_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_17 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1LA0LE_0RD0LF_0RC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1RA0RE_0LD0RF_0LC0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_18 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1LA0LE_1RF0LF_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1RA0RE_1LF0RF_0LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_19 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0LF_1LE0RE_1RA1LC_0LA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0RF_1RE0LE_1LA1RC_0RA0RC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_20 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RE_0RA0LE_0LD1LD_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LE_0LA0RE_0RD1RD_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_21 : ~halts (TM_from_str "1RB0LC_0LA0LF_1LD0RC_1RE0LB_0RF0RD_1RC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RF_1RD0LC_1LE0RB_0LF0LD_1LC1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_22 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LE_1LA1LG_1RF1LA_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RE_1RA1RG_1LF1RA_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_23 : ~halts (TM_from_str "1RB0LC_0LA1RD_0LD0RG_0RE1LC_1RF---_1LD0RC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_0RD0LG_0LE1RC_1LF---_1RD0LC_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2462_24 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1RC_1LA1LD_0RG1RF_1RC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1LC_1RA1RD_0LG1LF_1LC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
