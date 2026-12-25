(* CTL7D_099.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 99) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LE_1RD0LC_0RG0LF_0RF1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1RE_1LD0RC_0LG0RF_0LF1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_01 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LB0LD_1LE---_0RG0LF_0RF1LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RB0RD_1RE---_0LG0RF_0LF1RC_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD0RG_1LE1LD_1RF0LB_0RA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_0RD0LG_1RE1RD_1LF0RB_0LA0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD1RG_1LE1LD_1RF0LB_0RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_0RD1LG_1RE1RD_1LF0RB_0LA0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD0LE_1RE1RB_1LC1LB_0LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1LD0RE_1LE1LB_1RC1RB_0RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_05 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LA_1LE0LG_1RF0LD_---1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0RA_1RE0RG_1LF0RD_---1LA_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0RG_1LE0LD_0LF1LD_1RA1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0LG_1RE0RD_0RF1RD_1LA1RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_0LG0LC_0RG1RA_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_0RG0RC_0LG1LA_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_1RA0LC_0RG1RA_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_1LA0RC_0LG1LA_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_1RA0LC_0RG1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_1LA0RC_0LG1LA_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_1RA0LC_0RG1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_1LA0RC_0LG1LA_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0RG_0LG0LC_0RG1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0LG_0RG0RC_0LG1LA_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_12 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RA_0LE0LG_1LB0RC_1RF0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0LA_0RE0RG_1RB0LC_1LF0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_13 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RG_1LA0LB_1RA0LC_1RE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0LG_1RA0RB_1LA0RC_1LE1LA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_14 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1LC_1LA0LB_1RG0LC_0RC1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1RC_1RA0RB_1LG0RC_0LC1LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_15 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RE_1LE1LG_1RA1LB_---0LC_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LE_1RE1RG_1LA1RB_---0RC_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_16 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RG_1LA0LB_1RA0LC_1RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LG_1RA0RB_1LA0RC_1LE1LA_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_099_17 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD0LE_1LC0LB_1LC0LG_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD0RE_1RC0RB_1RC0RG_1LA0LG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_18 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LA0LB_1RA0LF_1LD1LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RA0RB_1LA0RF_1RD1RF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_19 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RA_0LE0LD_1LB0RF_0LB---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0LA_0RE0RD_1RB0LF_0RB---_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_20 : ~halts (TM_from_str "1RB0RE_0RC1LA_0RD0RA_1LD0LE_1RF1RD_1RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_0LD0LA_1RD0RE_1LF1LD_1LG---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_099_21 : ~halts (TM_from_str "1RB0RE_0RC1LG_0RD1LA_1RE---_0LF1RA_0LC1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0LD1RA_1LE---_0RF1LA_0RC1RA_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_22 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0RA_0LE---_1RG1LF_0LA0LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0LA_0RE---_1LG1RF_0RA0RC_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_23 : ~halts (TM_from_str "1RB0RE_0RC1RA_0RD1RA_1LE---_1RF0LG_1LA1RD_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0LD1LA_1RE---_1LF0RG_1RA1LD_0RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_099_24 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD0RD_0LA1RB_1LF0LD_1LG---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1RD0LD_0RA1LB_1RF0RD_1RG---_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
