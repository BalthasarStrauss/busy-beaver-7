(* CTL7D_2816.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2816) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_0LG0LA_1LA1RD_0RE0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_0RG0RA_1RA1LD_0LE0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1LE1RD_0LA0LF_1RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1RE1LD_0RA0RF_1LG1RA_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RG_---0LE_0LG1LF_0LA0LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LG_---0RE_0RG1RF_0RA0RC_0LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2816_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LF_1LA---_1LA0LC_0LG0RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0RF_1RA---_1RA0RC_0RG0LA_1LD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1RG_0RE0LG_1LF0RB_0LD---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0LD1LG_0LE0RG_1RF0LB_0RD---_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0LG_0RF1LA_1LA0LA_0LF1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0RG_0LF1RA_1RA0RA_0RF1LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RB1LA_1LA0LF_0LG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LB1RA_1RA0RF_0RG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LD_0RA1LA_1LB1LF_0RB1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RD_0LA1RA_1RB1RF_0LB1RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_08 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1RA_1LB0RF_0LA0LB_1RG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD1LA_1RB0LF_0RA0RB_1LG1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1LE0RD_0RF0LF_1LA1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LG_1RE0LD_0LF0RF_1RA1RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_10 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LA0LA_0RD0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RA0RA_0LD0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LC0RD_1LA1RF_1RA0LA_0LF0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0RC0LD_1RA1LF_1LA0RA_0RF0RG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RG_1RA1LE_1LA0LD_1RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LG_1LA1RE_1RA0RD_1LD1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_13 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RD1LD_1RE0LC_1RA1RF_0RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RG_1LD1RD_1LE0RC_1LA1LF_0LB0LC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_14 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0RE_1RC0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0LE_1LC0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_15 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0RG_1LF0RG_0RB0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0LG_1RF0LG_0LB0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LE0RD_1LC---_1RB1RF_1RC0LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RE0LD_1RC---_1LB1LF_1LC0RG_0LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_17 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RB0RD_1RE---_1LA0LA_1RA0LA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LB0LD_1LE---_1RA0RA_1LA0RA_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_18 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_1RE1LD_1LC0RD_1LD0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_1LE1RD_1RC0LD_1RD0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_19 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LA0RD_1RE1LF_1RF1RF_1LC0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RA0LD_1LE1RF_1LF1LF_1RC0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2816_20 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RD_1LE0RF_1LB1LF_1LG0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LD_1RE0LF_1RB1RF_1RG0LD_0RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_21 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_1LE1RG_0LC0LA_0RD0LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LC_1RE1LG_0RC0RA_0LD0RA_1RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_22 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LG_1RE---_1RF1RG_1LA0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RG_1LE---_1LF1LG_1RA0RF_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1RB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1LB1LG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2816_24 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RA_1LE1RD_0LD1LF_1RB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1LA_1RE1LD_0RD1RF_1LB1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
