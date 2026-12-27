(* CTL7D_3844.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3844) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_0LG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_0RG1LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3844_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RA_1LE1LB_1LB0LD_0RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LA_1RE1RB_1RB0RD_0LG---_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_03 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_1RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_1LG0RD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_04 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RD_1RE0LB_---0RF_1RC1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LD_1LE0RB_---0LF_1LC1RG_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_1RA1LE_1RA0LB_1RG0RD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_1LA1RE_1LA0RB_1LG0LD_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3844_06 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RE_1RF1LC_0LG0LD_0RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LE_1LF1RC_0RG0RD_0LA0LE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_07 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD1RF_1RA1LE_1LB0LB_1LD0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_0RD1LF_1LA1RE_1RB0RB_1RD0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_08 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LC_1LE1LD_1RA0LE_---1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RC_1RE1RD_1LA0RE_---1LG_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_09 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LC_1LE1LD_1RA0LE_---1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RC_1RE1RD_1LA0RE_---1LG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3844_10 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LA_0LF1LE_1LC0LE_1RA0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RA_0RF1RE_1RC0RE_1LA0LF_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3844_11 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1RA_1LB1LE_1LF0LD_1RC1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD1LA_1RB1RE_1RF0RD_1LC1LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_12 : ~halts (TM_from_str "1RB1RG_0RC1LB_1RD0LD_1LE---_1RF0LF_1RA1RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1LD0RD_1RE---_1LF0RF_1LA1LG_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RE_1LE---_1RA1LF_1LG0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LE_1RE---_1LA1RF_1RG0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_14 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_1RD0RE_1RA0LF_1LC1LF_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_1LD0LE_1LA0RF_1RC1RF_1LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_15 : ~halts (TM_from_str "1RB1RG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_16 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LA1RD_0RC1LE_---0LF_1RC0LD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RA1LD_0LC1RE_---0RF_1LC0RD_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_17 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0RA_0LD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_18 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0RD_1RA1LB_0RF1RC_1LG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0LD_1LA1RB_0LF1LC_1RG---_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_19 : ~halts (TM_from_str "1RB1RG_1LC0LG_1RF0LD_0RE0LE_0LB---_1RG0RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_1LF0RD_0LE0RE_0RB---_1LG0LF_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_1LE0RD_0LC0LE_1RF0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_1RE0LD_0RC0RE_1LF0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_21 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LE1RD_0RF0LB_1LD0LG_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RE1LD_0LF0RB_1RD0RG_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_22 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF0LG_0RD1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF0RG_0LD1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3844_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LB_0LE0LD_1LF1LD_0RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RB_0RE0RD_1RF1RD_0LA0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
