(* CTL7D_5681.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5681) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_00 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD0LF_1LE0LA_0LF1LD_1RA---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD0RF_1RE0RA_0RF1RD_1LA---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_01 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD1RC_1RE0LF_1LF---_0RC1LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1LD1LC_1LE0RF_1RF---_0LC1RA_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0RB_1RE---_1LF0RC_1LF1LA_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0LB_1LE---_1RF0LC_1RF1RA_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0LA_1LB0RE_1LF0LA_0RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0RA_1RB0LE_1RF0RA_0LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RA_1LF0LC_0RD---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LA_1RF0RC_0LD---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_05 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_1LA0LE_1RG0LF_0RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_1RA0RE_1LG0RF_0LG1RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_1LB0LA_1RF0RE_1RB0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_1RB0RA_1LF0LE_1LB0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_07 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_0RA1LE_0LF0RE_1RA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_0LA1RE_0RF0LE_1LA0RC_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RG_0RG---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC0RE_1LF0LG_0LG---_1LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD1LA_1RE1RD_1RF0LC_1LC---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD1RA_1LE1LD_1LF0RC_1RC---_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0RC_1RE---_1LF0RE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0LC_1LE---_1RF0LE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_11 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_0RD0RE_0RB1LF_0LG0RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_0LD0LE_0LB1RF_0RG0LF_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_12 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RE1LE_0RA0LA_1RB1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1LE1RE_0LA0RA_1LB1LA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_13 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD1RF_1LE0RE_0LA1LD_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD1LF_1RE0LE_0RA1RD_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RA_0RB1LE_1LD1RF_---0RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LA_0LB1RE_1RD1LF_---0LG_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_15 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RB_---1LE_1RB0LF_1RA1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LB_---1RE_1LB0RF_1LA1RD_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5681_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LA_1LF0LE_---1LA_1RB0RF_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RA_1RF0RE_---1RA_1LB0LF_0LF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_17 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_1LE0LG_1RF1RB_---1RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_1RE0RG_1LF1LB_---1LA_0RC0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE1LD_1LC0LG_1LF0LD_1LA---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_0RE1RD_1RC0RG_1RF0RD_1RA---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_19 : ~halts (TM_from_str "1RB0RA_0RC0RB_0RD0LE_1LD0LE_1RB0LF_1LG1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LB_0LD0RE_1RD0RE_1LB0RF_1RG1RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_20 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1RE_0LC---_1LF0RB_1LG1LA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1LE_0RC---_1RF0LB_1RG1RA_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_21 : ~halts (TM_from_str "1RB0RA_1LB1LC_1RD0RE_1RE0RD_1LF0LB_1LA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB1RC_1LD0LE_1LE0LD_1RF0RB_1RA0RG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_22 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LC_1LA0LG_1LF1RF_0RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RC_1RA0RG_1RF1LF_0LA0RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_23 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0LD_0LE---_1RF1LG_1RF0RA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RF0RD_0RE---_1LF1RG_1LF0LA_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5681_24 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_1LC1LD_---0LF_1LG1RA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LE0RD_1RC1RD_---0RF_1RG1LA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
