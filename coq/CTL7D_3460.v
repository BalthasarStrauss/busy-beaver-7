(* CTL7D_3460.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3460) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_00 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_1LE0LC_1LF1RF_1LB0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_1RE0RC_1RF1LF_1RB0RE_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LF0LD_1LA1LC_0LC---_1RA0LB_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1RF0RD_1RA1RC_0RC---_1LA0RB_0LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_02 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RA_1LE1RC_1RF1LD_0LD1RF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LA_1RE1LC_1LF1RD_0RD1LF_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_03 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD0RE_1LE1LF_0LF0LE_1RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_0LD0LE_1RE1RF_0RF0RE_1LA1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0LF_0LE1LB_1LB0RC_1RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0RF_0RE1RB_1RB0LC_1LA0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RF_0LE0LF_1RA0LD_1RE1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LF_0RE0RF_1LA0RD_1LE1LD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_06 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RA_0RE0RF_---1LA_1LB1LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD1LA_0LE0LF_---1RA_1RB1RG_1LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_07 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LC_1RE0RC_0RA1LF_0LB0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RC_1LE0LC_0LA1RF_0RB0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_08 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_1LF1RE_0RA1RE_---1RB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_1RF1LE_0LA1LE_---1LB_0LF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_09 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD1LB_1RF1RE_0LC1RC_1RB0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD1RB_1LF1LE_0RC1LC_1LB0LA_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_10 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LE0LD_0LE---_1RF0LB_1LB0RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_1RE0RD_0RE---_1LF0RB_1RB0LA_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_11 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_0RE1RA_1RF1LG_---1LD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_0LE1LA_1LF1RG_---1RD_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_---1RE_1LF1RA_0LB0LF_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA1LD_---1LE_1RF1LA_0RB0RF_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LE1RE_0RF1RG_---0LD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RE1LE_0LF1LG_---0RD_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD1LC_0RE0LD_1RF0LB_0RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD1RC_0LE0RD_1LF0RB_0LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_15 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LB_0RB1RD_1RF1LB_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RB_0LB1LD_1LF1RB_1RB0LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_16 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1LE1LD_1LF0RG_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1RE1RD_1RF0LG_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_17 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0LB0LC_1RF0RB_1LD---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0RB0RC_1LF0LB_1RD---_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_18 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0LA_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0RA_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_19 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LC_0RE1LE_1RG0LF_1RC1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RC_0LE1RE_1LG0RF_1LC1RF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RF0RE_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LF0LE_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_1RF0LE_0LC0LE_1LG1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_1LF0RE_0RC0RE_1RG1LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_0LE1LE_1RB1LF_1RG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_0RE1RE_1LB1RF_1LG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3460_23 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_0RA1LE_1RC0LF_1RG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RC_0LA1RE_1LC0RF_1LG1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3460_24 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RE0LD_0RF0LB_0LC1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1LE0RD_0LF0RB_0RC1LD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
