(* CTL7D_4171.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4171) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4171_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB1LG_1RF0LB_1LF1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB1RG_1LF0RB_1RF1LB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RB0LF_0LE1RB_1LG---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LB0RF_0RE1LB_1RG---_0RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LD_1RA0LF_1RC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RF1RD_1LA0RF_1LC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RB1LD_1RE0LF_1RC1RF_0LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LB1RD_1LE0RF_1LC1LF_0RC0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_0LE0LG_1LF1RA_1RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_0RE0RG_1RF1LA_1LA0RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_05 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1RD_1RC1LE_0RG0LB_1RG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1LD_1LC1RE_0LG0RB_1LG1RA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RE1RD_0RB1LA_0LF1LE_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LE1LD_0LB1RA_0RF1RE_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LC1LE_1LF0LC_0RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE0RD_1RC1RE_1RF0RC_0LB0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_08 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA1LF_1LF1RG_0LC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA1RF_1RF1LG_0RC0LD_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LC_1LB0RB_1RA1LF_---0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD0RC_1RB0LB_1LA1RF_---0RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LC_1LB0RB_1RA1LF_0RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD0RC_1RB0LB_1LA1RF_0LG0RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RA_0LC1RC_0RA0LF_1LF1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB1LA_0RC1LC_0LA0RF_1RF1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_12 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RC_0LE1RD_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LC_0RE1LD_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_0LG1LE_0LD0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_0RG1RE_0RD0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_14 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1RG_1RF1LA_---0LC_0RG1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD1LG_1LF1RA_---0RC_0LG1LD_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_15 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_1LE---_1RD0LF_0RB1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1LD1LA_1RE---_1LD0RF_0LB1RG_0RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_16 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RF0LC_1RB0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LF0RC_1LB0RG_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_17 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LC_1RA1LC_1LC0RD_1LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD0RC_1LA1RC_1RC0LD_1RG0LF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_18 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1LD_1RE0LE_0RG1LA_0LD1LF_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LF1RD_1LE0RE_0LG1RA_0RD1RF_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_19 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RD1LC_1RA1LE_1RC0LF_0RG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1LD1RC_1LA1RE_1LC0RF_0LG0RE_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_20 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1LB_0RD0LE_1LF0LG_1RA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1RD1RB_0LD0RE_1RF0RG_1LA1RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_21 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LD_1LB---_0RA0RE_1LC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RD_1RB---_0LA0LE_1RC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_22 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LC1LD_1LE1LB_1RA---_1RB0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1RC1RD_1RE1RB_1LA---_1LB0LG_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4171_23 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RE_1LB0LD_1RA0RD_0LG1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LE_1RB0RD_1LA0LD_0RG1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4171_24 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LG0LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RG0RD_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
