(* CTL7D_795.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 795) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_795_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RF0LD_0LE1LD_0RF1RA_1LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0LF0RD_0RE1RD_0LF1LA_1RB1LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LF0LD_1LE0RB_1RA0LD_1LG0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1RF0RD_1RE0LB_1LA0RD_1RG0RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA1RF_1LF0RB_0LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA1LF_1RF0LB_0RG---_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_795_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RD0LD_1LA0LA_0RB0RF_1LG0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LD0RD_1RA0RA_0LB0LF_1RG0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1RA1LB_1RF1LD_1RG1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1LA1RB_1LF1RD_1LG1LF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LB_1RD0RE_1RA0LB_0RG0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD1RB_1LD0LE_1LA0RB_0LG0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_06 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RA_0RB0LE_1LF0LE_1LD1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1LA_0LB0RE_1RF0RE_1RD1RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1RD1LE_1LC0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1LD1RE_1RC0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1LA_1RF1RC_1RG1LC_---0LC_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1RA_1LF1LC_1LG1RC_---0RC_0LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_09 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD---_1RE1LF_1LD1RA_0LA1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD---_1LE1RF_1RD1LA_0RA1RG_1RD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_10 : ~halts (TM_from_str "1RB0RF_0LB0RC_0RD0LF_1LE1RA_1LF0RG_1LC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_0LD0RF_1RE1LA_1RF0LG_1RC0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_11 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB1RA_0LF0LB_1RG0RF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1RB1LA_0RF0RB_1LG0LF_1RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_12 : ~halts (TM_from_str "1RB0RF_0LC---_1LG1LD_1LE1LC_0RA0LD_1RE0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RG1RD_1RE1RC_0LA0RD_1LE0LG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0RG_1RA1LD_1RG1LC_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0LG_1LA1RD_1LG1RC_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_14 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1LG_1LE0LD_0RA0LC_1LC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD1RG_1RE0RD_0LA0RC_1RC1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_15 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_1RE0LE_1RB1LD_1RC0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LA0RD_1LE0RE_1LB1RD_1LC0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_16 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LA1LA_1LC1RE_0RD0LG_0LE0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0RA1RA_1RC1LE_0LD0RG_0RE0RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_17 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RA0LD_0LE1LD_0LB1RB_1RC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LA0RD_0RE1RD_0RB1LB_1LC0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_18 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD0LC_1LE1LB_1RF0LE_1RE0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD0RC_1RE1RB_1LF0RE_1LE0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0RD_1LF1LB_1RD0LC_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0LD_1RF1RB_1LD0RC_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RG1LD_0LE1RB_1LA1LE_1RC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LG1RD_0RE1LB_1RA1RE_1LC0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_21 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG1LD_1RE0LD_1RA0LE_0LD1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LG1RD_1LE0RD_1LA0RE_0RD1LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_22 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_0LC0LC_1RA0LE_0RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_0RC0RC_1LA0RE_0LG1LB_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1LA0LC_1RF1RG_0LF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1RA0RC_1LF1LG_0RF1LA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_795_24 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD0LB_1RE1LE_1LG1RA_1LB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RD0RB_1LE1RE_1RG1LA_1RB1LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
