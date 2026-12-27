(* CTL7D_5721.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5721) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5721_00 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RF_1LE0RA_1RG1LF_0LD1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1LF_1RE0LA_1LG1RF_0RD1LG_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_01 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_0LD0RB_1RE1LD_1RC1RF_0RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_02 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD1LA_0RE1RE_1LC1RD_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD1RA_0LE1LE_1RC1LD_1RG0RB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_03 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD1RC_1LE1LF_1RE0RA_0LB0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD1LC_1RE1RF_1LE0LA_0RB0RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_04 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LC0RD_0LE1RD_---0LF_1RA1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RC0LD_0RE1LD_---0RF_1LA1RG_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_05 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LC1RD_0RB---_0RF0RG_1LG0RD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_0RC1LD_0LB---_0LF0LG_1RG0LD_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_06 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD0RD_1LB0LE_1RF0LA_1RG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD0LD_1RB0RE_1LF0RA_1LG---_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5721_07 : ~halts (TM_from_str "1RB0RC_1LA1RD_1RE0RB_1RE1RC_1LF0LG_---1LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LD_1LE0LB_1LE1LC_1RF0RG_---1RE_0RA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5721_08 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD1LE_0LE1LF_0RA0LC_1LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_1RD1RE_0RE1RF_0LA0RC_1RG0RD_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LD1LC_1RE1LD_0RF0LG_1LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0RD1RC_1LE1RD_0LF0RG_1RA1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LG0LD_0RE1LE_0RB1LF_1LB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RG0RD_0LE1RE_0LB1RF_1RB0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_11 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RE0RD_0LG1RC_0LF1LA_1LG---_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0LE0LD_0RG1LC_0RF1RA_1RG---_0RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5721_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LC_0RE1LG_0RB0LF_---1RA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RC_0LE1RG_0LB0RF_---1LA_1RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_13 : ~halts (TM_from_str "1RB0RC_1RC0LA_0RD0LE_1LB1RF_0RG1LF_1LE0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_0LD0RE_1RB1LF_0LG1RF_1RE0RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_14 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RF_0LE0RA_0RB1LG_1RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_1RD1LF_0RE0LA_0LB1RG_1LG---_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_15 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LF_1RE---_1LC1RF_0LB0RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RG_0LD0RF_1LE---_1RC1LF_0RB0LA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_16 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LG1LD_1LE0LD_0RF0LC_1RB1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_0RG1RD_1RE0RD_0LF0RC_1LB1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_17 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0LF_0RE1LC_1LD1RE_0LA1LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0RD0RF_0LE1RC_1RD1LE_0RA1RG_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_18 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1LD_0RE1LF_1LF1RE_1RE1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RB1RD_0LE1RF_1RF1LE_1LE1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_19 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1LA_1LE0RG_0LD1LF_0LA---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1RA_1RE0LG_0RD1RF_0RA---_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_20 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RE_0RC1LG_1LB1RC_0LA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD1LE_0LC1RG_1RB1LC_0RA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_21 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LE_1RA0RD_0RE0LF_1LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RE_1LA0LD_0LE0RF_1RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_22 : ~halts (TM_from_str "1RB0RD_1LB1RC_1LF1RD_0RE1RC_1RC---_0RA0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1LC_1RF1LD_0LE1LC_1LC---_0LA0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_23 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RE_1LF0RG_1LE1RA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LE_1RF0LG_1RE1LA_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5721_24 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0LC_1LD1RE_1RG1LF_1LG0LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD0RC_1RD1LE_1LG1RF_1RG0RE_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
