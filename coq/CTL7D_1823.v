(* CTL7D_1823.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1823) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LD_0LF0LG_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RD_0RF0RG_1LA0RF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RG_---1LE_0LF1RB_1RG0LC_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LG_---1RE_0RF1LB_1LG0RC_0RA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_02 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD0RA_1LE0LD_0LF0LD_0RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1LD0LA_1RE0RD_0RF0RD_0LB0LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RE_1LF0LE_1RF0LB_1RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LE_1RF0RE_1LF0RB_1LA0RD_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_1LE0LD_1LB1LE_1RC1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_1RE0RD_1RB1RE_1LC1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1823_05 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1RA_0RF1LE_0LA0LB_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1LA_0LF1RE_0RA0RB_1LG1LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD1RA_1RA0LE_0RA0LD_0RG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD1LA_1LA0RE_0LA0RD_0LG---_1RG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1823_07 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RB_0LE0LD_1LA1LC_---1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LB_0RE0RD_1RA1RC_---1LG_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA0RC_1RF0LC_1LE0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RE_1LA0LC_1LF0RC_1RE0LB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_09 : ~halts (TM_from_str "1RB0RG_0LC---_0LA1LD_1RE0LC_0RA1RF_0RG0RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RA1RD_1LE0RC_0LA1LF_0LG0LA_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_10 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LA0RB_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RA0LB_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1823_11 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RA0LD_1LE0RD_0LC0LC_0RA---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1LA0RD_1RE0LD_0RC0RC_0LA---_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_12 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0RA_0LC0LE_0LF0LD_1RF1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RA0LA_0RC0RE_0RF0RD_1LF1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_---0LE_1RC0LC_0LA1LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LF1RD_---0RE_1LC0RC_0RA1RG_1RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_15 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0RD_1RC0LE_1RC0LG_1LG1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LF0LD_1LC0RE_1LC0RG_1RG1LA_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_16 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RA0LD_1RE0LF_1LF0RF_1LD0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1LA0RD_1LE0RF_1RF0LF_1RD0RC_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_17 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LD1RB_1RA1RE_0LF---_0LB1LF_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1RD1LB_1LA1LE_0RF---_0RB1RF_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_18 : ~halts (TM_from_str "1RB0RG_1LC0LE_---0RD_0LA1LE_1RF0LF_0RG1LB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---0LD_0RA1RE_1LF0RF_0LG1RB_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE---_1LF0LF_1LC1LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE---_1RF0RF_1RC1RE_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_---0RC_1LF0LF_1RB0LE_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1LD_---0LC_1RF0RF_1LB0RE_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_22 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LG1LD_0LE0RB_1LF0RE_0LB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RG1RD_0RE0LB_1RF0LE_0RB---_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_23 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LB_1RE0LC_1RF1RD_1LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD0RB_1LE0RC_1LF1LD_1RD0LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1823_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1LE0LG_1RF1LA_1LF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_1RE0RG_1LF1RA_1RF1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
