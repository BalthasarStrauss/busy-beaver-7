(* CTL7D_6084.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6084) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RB1RA_0LG0RE_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_0LE1RF_0LB1LA_0RG0LE_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LG1LD_0LE1LA_0RE1RC_1LB0RF_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG1RD_0RE1RA_0LE1LC_1RB0LF_0RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_02 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RE_1LF1LE_0LF0LE_0RG0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LE_1RF1RE_0RF0RE_0LG0RD_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_03 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RG_0LF1LE_0RC0LD_1RC0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LG_0RF1RE_0LC0RD_1LC0RF_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_04 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RC_1LB1LF_1LA1LF_0RG0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LC_1RB1RF_1RA1RF_0LG0RG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_05 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1RE0RA_1LB0RB_1LE0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RE_1LE0LA_1RB0LB_1RE0RG_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_06 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RE_0LF1LE_0RG0LD_0LE1RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LE_0RF1RE_0LG0RD_0RE1LA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_07 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RG_1LE1RC_0LA0LB_1LG0LE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LG_1RE1LC_0RA0RB_1RG0RE_1RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6084_08 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RD_1LE0LD_0LF1RF_1RA1RC_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LD_1RE0RD_0RF1LF_1LA1LC_0LE0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6084_09 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LB_1LE1RE_1LF0LE_1RG0RC_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RB_1RE1LE_1RF0RE_1LG0LC_1LA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6084_10 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LC_0RE1LD_0RA1RF_1LF1LC_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RC_0LE1RD_0LA1LF_1RF1RC_1LE1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_11 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LG1LA_1RA0RE_1RF---_1LC0RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RG1RA_1LA0LE_1LF---_1RC0LF_1RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_12 : ~halts (TM_from_str "1RB0LA_0LC1RB_1RD0RC_0RE1LE_1LF0RB_1LD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LB_1LD0LC_0LE1RE_1RF0LB_1RD1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LC_1LE0LF_0RB1LA_0RE0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RC_1RE0RF_0LB1RA_0LE0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LD1LA_1LE1LF_0RG1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RD1RA_1RE1RF_0LG1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LE0RB_1LF1LA_---1LG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RE0LB_1RF1RA_---1RG_0LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LE1LF_1LD1LA_0RG1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RE1RF_1RD1RA_0LG1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6084_17 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_0LD0RE_1RB1RF_---0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1LD1RB_0RD0LE_1LB1LF_---0LG_1RD0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_18 : ~halts (TM_from_str "1RB0LB_0RC0RG_0RD0RF_1LE---_0LE1RA_1LF0RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0LD0LF_1RE---_0RE1LA_1RF0LB_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_19 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LA1LB_1LF1RE_---1LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD0RG_1RA1RB_1RF1LE_---1RC_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_20 : ~halts (TM_from_str "1RB0LB_1LC---_1LG1LD_1RE1LE_1RF0RE_1LA0RC_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RG1RD_1LE1RE_1LF0LE_1RA0LC_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_21 : ~halts (TM_from_str "1RB0LB_1LC0RB_0RF0LD_1LE1RA_1LA0LG_1LB1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_0LF0RD_1RE1LA_1RA0RG_1RB1LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_22 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LE1RD_0RF1RC_0RA0LE_0RG1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1RE1LD_0LF1LC_0LA0RE_0LG1RG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_23 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RE0RD_1RE1RC_1LA1RD_0LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LE0LD_1LE1LC_1RA1LD_0RG0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6084_24 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RF_1LG0LE_0LG1LB_0RG1RC_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LF_1RG0RE_0RG1RB_0LG1LC_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
