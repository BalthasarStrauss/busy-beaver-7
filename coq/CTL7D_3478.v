(* CTL7D_3478.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3478) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF1LD_0RE0LC_0RC1LB_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF1RD_0LE0RC_0LC1RB_0LG0RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG---_1RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_02 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1LC_0RE0LD_1RA---_1LF0LG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RD1RC_0LE0RD_1LA---_1RF0RG_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_03 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_1RA0LC_1LC1LC_1LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_1LA0RC_1RC1RC_1RA0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3478_04 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1RA_1RG1LE_0LA0LB_1RD1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1LA_1LG1RE_0RA0RB_1LD1LC_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_05 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RA_1LE0LD_1RB1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1LA_1RE0RD_1LB1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_06 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LD_---1LE_1LG1LA_1RA0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0RD_---1RE_1RG1RA_1LA0RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_07 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_08 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RE0LD_1LB1LC_0RD0RF_0RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1LE0RD_1RB1RC_0LD0LF_0LA0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_09 : ~halts (TM_from_str "1RB0RG_0LC1LC_1RD1LC_1RA1LE_---0LF_0RG0LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RC_1LD1RC_1LA1RE_---0RF_0LG0RD_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_10 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LF_0RE1LF_1LC---_1RG1LB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RF_0LE1RF_1RC---_1LG1RB_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_0RD1LG_1LE0LD_1LF0LF_1RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_0LD1RG_1RE0RD_1RF0RF_1LB0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_12 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0RA_1LB1LF_0LD0LE_1LA1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD0LA_1RB1RF_0RD0RE_1RA1LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0RC_1RE0LD_0LF1RA_---1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0LC_1LE0RD_0RF1LA_---1RG_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_14 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_0RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_0LG0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_15 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RD1LA_1RE---_0LF0RF_1RA1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_0LD1RA_1LE---_0RF0LF_1LA1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_16 : ~halts (TM_from_str "1RB0RG_1LC0LD_---1LA_1LF1RE_0RD1LC_0LA---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---1RA_1RF1LE_0LD1RC_0RA---_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_17 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RE0LD_0LC1LF_1RE0RA_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LE0RD_0RC1RF_1LE0LA_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3478_18 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RE0RD_1RF1LE_1LB1RC_---0RA_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LE0LD_1LF1RE_1RB1LC_---0LA_1LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_19 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF1LD_1LE0LE_1RB0LD_---0RA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF1RD_1RE0RE_1LB0RD_---0LA_0RD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF0LC_1RA1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF0RC_1LA1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_1RC0LE_1LA1LD_1RA1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_1LC0RE_1RA1RD_1LA1RF_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA1LD_1RD1LE_1LA0LC_1RA0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA1RD_1LD1RE_1RA0RC_1LA0LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3478_23 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_1RA1LB_1LF0RF_1LE1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LE_1LA1RB_1RF0LF_1RE1LD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3478_24 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RF_1RE0LD_0RC1LB_1LD1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LF_1LE0RD_0LC1RB_1RD1LA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
