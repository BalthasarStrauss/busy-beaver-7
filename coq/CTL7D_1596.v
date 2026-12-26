(* CTL7D_1596.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1596) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_00 : ~halts (TM_from_str "1RB1RE_0RC1RG_0RD1RF_0RE0LA_0LF0LD_0RG1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_0LD1LF_0LE0RA_0RF0RD_0LG1RA_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_01 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD---_1LE0LD_0LF0RD_1RA1LF_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD---_1RE0RD_0RF0LD_1LA1RF_1LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_02 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0LB_1RA1LC_1RF0RA_1LC---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0RB_1LA1RC_1LF0LA_1RC---_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1596_03 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RA_1RA0LD_1LF1RC_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0LA_1LA0RD_1RF1LC_---0RG_1LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_04 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LC_0LE0RE_1RF0LC_0RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1RC_0RE0LE_1LF0RC_0LA0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_05 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LC_1RA0LD_1RF0LF_0LC0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1RC_1LA0RD_1LF0RF_0RC0LE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_06 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LF_1RA0RE_1LD0LF_1LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1RF_1LA0LE_1RD0RF_1RC0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RF_0LE---_1RB0LF_1RA0LE_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1LF_0RE---_1LB0RF_1LA0RE_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1596_08 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LD_1LC0LE_1LB0RF_1RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RD_1RC0RE_1RB0LF_1LA---_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1596_09 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LD_1LC0LE_1LB0RF_1RA---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RD_1RC0RE_1RB0LF_1LA---_0RE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1596_10 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LD_1LC0LE_1LB0RF_1RA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RD_1RC0RE_1RB0LF_1LA---_1RB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_11 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LE_0LA0RE_1LC0LF_1RA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RE_0RA0LE_1RC0RF_1LA1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_12 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0RC_1LE1RF_0LF0LD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0LC_1RE1LF_0RF0RD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_13 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0RD_1LE1RD_1RA0LF_0LE0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0LD_1RE1LD_1LA0RF_0RE0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_14 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LD_0RE0LG_1LF1RD_1RF0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RD_0LE0RG_1RF1LD_1LF0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_15 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LD_1RE1LF_1LG0LF_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RD_1LE1RF_1RG0RF_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_16 : ~halts (TM_from_str "1RB1RE_1LB0RC_0LE1LD_1LE1LC_0RF1LG_1RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_0RE1RD_1RE1RC_0LF1RG_1LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_17 : ~halts (TM_from_str "1RB1RE_1LB0RC_1LD1LC_1LE1LG_1LF0RA_1RD0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_1RD1RC_1RE1RG_1RF0LA_1LD0RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_18 : ~halts (TM_from_str "1RB1RE_1LB0RC_1RD1LA_1LE0RA_1LG0LF_1LA0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_1LD1RA_1RE0LA_1RG0RF_1RA0RC_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_19 : ~halts (TM_from_str "1RB1RE_1LB0RC_1RF1LD_0RA0LG_1LF1RA_---1LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_1LF1RD_0LA0RG_1RF1LA_---1RC_0RD1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_20 : ~halts (TM_from_str "1RB1RE_1LB1LC_0LD1LE_0LE1RB_1RF0LE_0RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_0RD1RE_0RE1LB_1LF0RE_0LG0LD_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_21 : ~halts (TM_from_str "1RB1RE_1LB1LC_0LD1LE_1RD1RB_1RF0LE_0RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_0RD1RE_1LD1LB_1LF0RE_0LG0LD_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_22 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LA_1RA1LF_1LB1RD_0LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RA_1LA1RF_1RB1LD_0RG0LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_23 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LD_1RA1LC_0RG1LF_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RD_1LA1RC_0LG1RF_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1596_24 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LD_1RA1LC_0RG1RF_0RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RD_1LA1RC_0LG1LF_0LA1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
