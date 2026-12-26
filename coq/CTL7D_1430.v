(* CTL7D_1430.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1430) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_00 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RD0LB_0RE---_0RF1RA_1LB1RF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1LD0RB_0LE---_0LF1LA_1RB1LF_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_01 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RD1LC_1LA1LE_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1LD1RC_1RA1RE_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_02 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RE0RD_1RC0LF_0RF0RA_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1LE0LD_1LC0RF_0LF0LA_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1430_03 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF1RD_1LE0LG_1LF1LE_1RD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1LF1LD_1RE0RG_1RF1RE_1LD0RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_04 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0LC_1LE1LD_0RF0LA_1RA1RG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0RD0RC_1RE1RD_0LF0RA_1LA1LG_1LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1430_05 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE0LD_1LG1RF_1RE1LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0RD0LG_1RE0RD_1RG1LF_1LE1RC_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1430_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0LB_1LF0RG_1LG0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LE_1RE0RB_1RF0LG_1RG0RF_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RG_1LD1LE_0LF0LE_1RB0LA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LG_1RD1RE_0RF0RE_1LB0RA_0RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_08 : ~halts (TM_from_str "1RB1RC_0RC---_1LC1LD_0LE0LA_0RF1LF_1RG0LC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RC1RD_0RE0RA_0LF1RF_1LG0RC_1LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE1LE_0LF1LD_1LG1LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE1RE_0RF1RD_1RG1RE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE1RD_1LG1LF_1RE0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE1LD_1RG1RF_1LE0RE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1RA0LA_0RD0LF_0LG1LE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1LA0RA_0LD0RF_0RG1RE_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LE1LG_1LF1LD_1RA0RC_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LF_0RE1RG_1RF1RD_1LA0LC_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_1LE1LD_1LF0LE_0LA1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_1RE1RD_1RF0RE_0RA1LG_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_14 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1LE_1RE0LG_0RF0RG_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1RE_1LE0RG_0LF0LG_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_15 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RE_1LE1LD_1RG1LF_0LE0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LE_1RE1RD_1LG1RF_0RE0RF_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_16 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_1RE1LD_0RF0RA_1LC0LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LG_1LE1RD_0LF0LA_1RC0RF_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1430_17 : ~halts (TM_from_str "1RB1RC_0RC0LA_1LD0RF_0LE0LD_0RF1LF_1RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_1RD0LF_0RE0RD_0LF1RF_1LA0RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1430_18 : ~halts (TM_from_str "1RB1RC_0RC0LA_1RD1RG_1LE0RA_1RA0LF_0LE1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_1LD1LG_1RE0LA_1LA0RF_0RE1RE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_19 : ~halts (TM_from_str "1RB1RC_0RC0LB_0RD0LD_1LE1RD_0LF0LB_1LG---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_0LD0RD_1RE1LD_0RF0RB_1RG---_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_20 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RA_0LA0LE_1LD0LF_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD1LA_0RA0RE_1RD0RF_1RA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_21 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RA_0LE1LG_0LF1LE_1LB0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD1LA_0RE1RG_0RF1RE_1RB0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_22 : ~halts (TM_from_str "1RB1RC_0RC0LD_0RD1LF_1LD0LE_1RF0LD_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_0LD1RF_1RD0RE_1LF0RD_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_23 : ~halts (TM_from_str "1RB1RC_0RC0LD_0RD1LF_1LD0LE_1RF0LE_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_0LD1RF_1RD0RE_1LF0RE_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1430_24 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LA1RA_---1LE_---1LF_1LG0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RA1LA_---1RE_---1RF_1RG0RF_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
