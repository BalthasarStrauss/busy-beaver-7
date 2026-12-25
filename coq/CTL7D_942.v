(* CTL7D_942.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 942) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_00 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RF1LD_1RE0RF_1LA0RD_0LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_0LF1RD_1LE0LF_1RA0LD_0RE0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_01 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RC1LD_1RE0RF_1LA0RD_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LC1RD_1LE0LF_1RA0LD_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_02 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RC1LD_1RE0RF_1LA0RD_1LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LC1RD_1LE0LF_1RA0LD_1RC0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_03 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RD1LC_1LA1LE_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LD1RC_1RA1RE_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_942_04 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE1RD_0RB0LF_1LA0RC_0LC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LE1LD_0LB0RF_1RA0LC_0RC0RD_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_05 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RE_1LD0LA_0LG1RF_1LD1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_0LD1LE_1RD0RA_0RG1LF_1RD1LG_1LA0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_1RD1LE_1RA0LF_0LE0LG_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_1LD1RE_1LA0RF_0RE0RG_1RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_942_07 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LC_1RE0RG_1LF1RA_1LG1LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RC_1LE0LG_1RF1LA_1RG1RF_1LG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_08 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LF_1RE0RC_1LF0RA_1LC0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RF_1LE0LC_1RF0LA_1RC0RG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_09 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RA_0LE0LF_1RG1LC_0LE1LF_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LA_0RE0RF_1LG1RC_0RE1RF_0LG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_10 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RG_1LE1LG_1LB1LF_0LA0LD_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LG_1RE1RG_1RB1RF_0RA0RD_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_11 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RF_0LE1LG_1RA0LB_1LC1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LF_0RE1RG_1LA0RB_1RC1LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_942_12 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD1LA_1LE0RA_0RC1LF_0LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD1RA_1RE0LA_0LC1RF_0RG0RE_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_13 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD1LA_1LE0RA_1LB1LF_1LG0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD1RA_1RE0LA_1RB1RF_1RG0LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_14 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD1LA_1LE0RA_1RD0LF_1LG1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD1RA_1RE0LA_1LD0RF_1RG1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_15 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD1RF_1LE0RB_1RB0LB_1RD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD1LF_1RE0LB_1LB0RB_1LD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_16 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LA0LE_0RE1RD_1LC1LF_1LG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1RA0RE_0LE1LD_1RC1RF_1RG0LC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_17 : ~halts (TM_from_str "1RB1LC_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1LC1RG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_18 : ~halts (TM_from_str "1RB1LC_0RC0LD_1RD1RG_1LE0LC_0LC0LF_1LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1LD1LG_1RE0RC_0RC0RF_1RB0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_19 : ~halts (TM_from_str "1RB1LC_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1LB1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1RB1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_20 : ~halts (TM_from_str "1RB1LC_0RC0LE_1RD0LA_1LE1RA_1LC0LF_1LG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_1LD0RA_1RE1LA_1RC0RF_1RG1LB_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_21 : ~halts (TM_from_str "1RB1LC_0RC0LF_1RD0LG_1RE0RA_1LB---_1LG1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1LD0RG_1LE0LA_1RB---_1RG1RF_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_22 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RE_0LA0LB_0LF0LE_1RF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LE_0RA0RB_0RF0RE_1LF1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_23 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD0RA_1LE0RF_1LB1LD_0RC0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD0LA_1RE0LF_1RB1RD_0LC0LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_942_24 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD1LC_1LE1RB_---0LF_0LA1LB_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD1RC_1RE1LB_---0RF_0RA1RB_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
