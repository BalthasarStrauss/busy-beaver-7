(* CTL7D_2669.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2669) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2669_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LF_0RG0RE_1RC1RD_---1RE_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RF_0LG0LE_1LC1LD_---1LE_1RG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2669_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0RF_1LC1LE_1RC0LG_0RB0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0LF_1RC1RE_1LC0RG_0LB0LD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1RF_0RG1RB_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1LF_0LG1LB_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE0RE_1RF1RB_1RB0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE0LE_1LF1LB_1LB0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB0RG_0RF0RF_1RD1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB0LG_0LF0LF_1LD1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_05 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD1LE_0LE1RC_1LA1LG_0RA0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0LD1RE_0RE1LC_1RA1RG_0LA0LF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LD_1LE0LG_1LF0LG_1LA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RD_1RE0RG_1RF0RG_1RA0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_07 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD0RF_0RE---_1LF1RC_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD0LF_0LE---_1RF1LC_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_08 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1RC_1LE0RC_0LF0LE_0LG0RC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LD1LC_1RE0LC_0RF0RE_0RG0LC_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_09 : ~halts (TM_from_str "1RB0LC_1LC0RC_---1RD_1RA0LE_1LG1LF_1LD1LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_---1LD_1LA0RE_1RG1RF_1RD1RE_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_0LE1LA_0RF0LF_0RB---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG0RD_0RE1RA_0LF0RF_0LB---_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC1LE_0RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC1RE_0LG0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2669_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1LF_0RB0RE_1LG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE1RF_0LB0LE_1RG1RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2669_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG0LD_1RE1LA_1RB0RF_0LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RG0RD_1LE1RA_1LB0LF_0RE0LB_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1RB1LC_1RG0RF_1LC1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1LB1RC_1LG0LF_1RC1LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_15 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0RC_0LE---_1RF0LG_1LG1RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0LC_0RE---_1LF0RG_1RG1LB_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_16 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RG_0LE0RF_1LC1LE_0LA1RF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LG_0RE0LF_1RC1RE_0RA1LF_1LB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_17 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RG_1LE0RC_0RA0LF_0LE1LD_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LG_1RE0LC_0LA0RF_0RE1RD_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_18 : ~halts (TM_from_str "1RB0LC_1RC0LB_1RD0RE_0LE0RF_1RF1RE_1LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RB_1LD0LE_0RE0LF_1LF1LE_1RG1LA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_19 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD1RG_0LE0LD_1RE0RA_0RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD1LG_0RE0RD_1LE0LA_0LA1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_20 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA0RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_21 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LC1LC_0RA1LF_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_1RC1RC_0LA1RF_1LG0RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2669_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_0LC0LE_1LA0LE_0RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_0RC0RE_1RA0RE_0LC1LG_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2669_23 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RE_1RF0LE_0RF0LD_1LD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LE_1LF0RE_0LF0RD_1RD1LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2669_24 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD0LE_1LE1RF_---0LF_1RG1LA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1LD0RE_1RE1LF_---0RF_1LG1RA_0LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
