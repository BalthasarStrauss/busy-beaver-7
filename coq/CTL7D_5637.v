(* CTL7D_5637.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5637) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_00 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD1LD_0RE0RD_0LF0LB_1RG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1LD1RD_0LE0LD_0RF0RB_1LG---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RB_1RG0LE_0RG1LF_0LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LB_1LG0RE_0LG1RF_0RA0RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5637_02 : ~halts (TM_from_str "1RB1LG_1RC1RB_1RD0LE_1RE0RC_1RF1LC_0LG---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1LD0RE_1LE0LC_1LF1RC_0RG---_0LD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5637_03 : ~halts (TM_from_str "1RB1RA_0RC0RA_0RD---_0RE1LG_1LF1RG_0LF1LA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0LD---_0LE1RG_1RF1LG_0RF1RA_0RG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_04 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1LE0RD_1RA0LF_1LG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RD0LA_1RE0LD_1LA0RF_1RG0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_05 : ~halts (TM_from_str "1RB1RA_1LC---_1LE1LD_1LC1LF_0RA0LF_0RE0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RE1RD_1RC1RF_0LA0RF_0LE0RG_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5637_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0LC1LE_0RF0LG_---1LC_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0RC1RE_0LF0RG_---1RC_0RF0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LC_1LE1LG_1LF0RB_1RB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RC_1RE1RG_1RF0LB_1LB0RD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5637_08 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LG_---0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RG_---0LA_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_09 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LE0LD_0LC0RF_1RF1LD_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_0RE0RD_0RC0LF_1LF1RD_1LG---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_10 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_0RE1LF_0RB0RA_0LG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RC_0LE1RF_0LB0LA_0RG0RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_11 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_0RE1LF_0RB0RA_0LG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RC_0LE1RF_0LB0LA_0RG0RB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_12 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LG1LD_0RB0LC_0RD1RF_0RG---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RG1RD_0LB0RC_0LD1LF_0LG---_1RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_13 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_0LE0LF_1RC0RA_0RE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_0RE0RF_1LC0LA_0LE0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_14 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_1LE1LF_1LF0LC_0RG0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_---0RD_1RE1RF_1RF0RC_0LG0RG_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_15 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD1LB_1RE0RA_1LC1RF_---0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD1RB_1LE0LA_1RC1LF_---0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5637_16 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LC0RD_0RE---_0RF1LC_1LG1RC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_0RC0LD_0LE---_0LF1RC_1RG1LC_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_17 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1LE_1LC0LA_1LC0RF_---0RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1RE_1RC0RA_1RC0LF_---0LG_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_18 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LC_1LE1LD_0RB1LC_---0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RC_1RE1RD_0LB1RC_---0LG_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_19 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD1LC_0RD1LE_1RF0LE_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD1RC_0LD1RE_1LF0RE_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_20 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD---_0LD1RA_0RF0RG_1LF0RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD---_0RD1LA_0LF0LG_1RF0LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_21 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_22 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RD1LB_1LE1RD_0LF1LF_1LG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RE_0LD1RB_1RE1LD_0RF1RF_1RG0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5637_23 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RE_1LB0LF_0RF1RA_1RG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD0LE_1RB0RF_0LF1LA_1LG0RA_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5637_24 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD1RA_1LE0RG_1LF0LE_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LD_0RD1LA_1RE0LG_1RF0RE_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
