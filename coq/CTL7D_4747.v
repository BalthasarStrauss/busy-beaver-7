(* CTL7D_4747.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4747) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_0LE0RB_1RF0LG_1RD1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_0RE0LB_1LF0RG_1LD1RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LB_1RB1LC_1RA1RF_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD0RB_1LB1RC_1LA1LF_1LG1LC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_02 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0RB_1RE0LG_0RB1RE_---0LC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA0LB_1LE0RG_0LB1LE_---0RC_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LA_1RE1RF_0LC1RC_1LE0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RA_1LE1LF_0RC1LC_1RE0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_04 : ~halts (TM_from_str "1RB1LF_1LC---_1LA0LD_1RE1LD_1LA0RG_1RG0LC_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RA0RD_1LE1RD_1RA0LG_1LG0RC_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_05 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LE1LD_0LB1RF_1RA1RF_0RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RE1RD_0RB1LF_1LA1LF_0LG0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_0LE0RF_1RD1LA_1RD0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_0RE0LF_1LD1RA_1LD0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_0RB0RD_0RG0LA_1LA1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_0LB0LD_0LG0RA_1RA1RE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_09 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RB_1LE1RF_1LG0LA_0LE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD0LB_1RE1LF_1RG0RA_0RE0RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_10 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD---_1RE1LD_0LF0RB_1RD0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0LD---_1LE1RD_0RF0LB_1LD0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LE_1LC1RF_1LA0LB_1LD0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD1RE_1RC1LF_1RA0RB_1RD0LF_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_12 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD---_1RE0RA_1RA0LF_1LA1LE_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD---_1LE0LA_1LA0RF_1RA1RE_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RA_1LE0LF_---0RD_1LA1RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LA_1RE0RF_---0LD_1RA1LC_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4747_14 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RC_1LE0RC_1LG0LF_0LG0LE_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LC_1RE0LC_1RG0RF_0RG0RE_0LD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_15 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_0RA1LE_0RC0LB_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LF1RD_0LA1RE_0LC0RB_1LG1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4747_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RE1LD_1LB0LD_0LG0RF_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LE1RD_1RB0RD_0RG0LF_1LA0LF_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_17 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_1RE0LG_0RE0RF_0RB---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LA0RD_1LE0RG_0LE0LF_0LB---_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_18 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD0LC_1RE1LD_0RF1RE_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD0RC_1LE1RD_0LF1LE_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_19 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LG1RD_1LE0RD_1LF0LA_0LE1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0RG1LD_1RE0LD_1RF0RA_0RE1RC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_20 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_0RE1LF_1LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_0LE1RF_1RE0RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_21 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_1LE1LF_1LE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_1RE1RF_1RE0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_22 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0RA_1LE1LD_1LB0LE_0RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0LA_1RE1RD_1RB0RE_0LG0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_23 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RA_1LE0LG_1LB0LC_1RE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LA_1RE0RG_1RB0RC_1LE0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4747_24 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RB1LC_1RA1RF_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LB1RC_1LA1LF_1LG1LC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
