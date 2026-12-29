(* CTL7D_6640.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6640) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RE0LD_0LE1LG_0RF1RG_1LG1RE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LE0RD_0RE1RG_0LF1LG_1RG1LE_1RC0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_01 : ~halts (TM_from_str "1RB---_0LC0RF_0LE1RD_0RC1RF_1LF0LF_0RG0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RE1LD_0LC1LF_1RF0RF_0LG0RC_1RC0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_02 : ~halts (TM_from_str "1RB---_0LC1LE_0RA1RD_1RE0LB_0LF0RG_0RD1LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_0LA1LD_1LE0RB_0RF0LG_0LD1RF_1LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_04 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1RB_1LE0LA_0LF0LD_1LG0LB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD1LB_1RE0RA_0RF0RD_1RG0RB_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_05 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LF_1RG1LE_1LB0LE_1LE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RF_1LG1RE_1RB0RE_1RE0LA_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RC0RE_1RA0LF_1LG0LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LC0LE_1LA0RF_1RG0RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_0RA1LF_0LE0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_0LA1RF_0RE0RC_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_08 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LE1LD_1RE0LB_1RG0RF_1RE---_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0RE1RD_1LE0RB_1LG0LF_1LE---_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_09 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RE1LD_1LB1RF_0RB1RD_0RA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0LE1RD_1RB1LF_0LB1LD_0LA1LG_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RG0LD_1LA0LD_1LF0RB_0LB1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LG0RD_1RA0RD_1RF0LB_0RB1LE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_11 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RG1LD_1RE0RA_0RF1RE_1LB0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LG1RD_1LE0LA_0LF1LE_1RB0RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_0LF0LA_0RF1LF_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_0RF0RA_0LF1RF_1LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RF_0RE0RA_1LF1RF_0LA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LF_0LE0LA_1RF1LF_0RA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_0RB1RD_1RC0LC_0RG1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RA0LD_0LB1LD_1LC0RC_0LG1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_15 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD1RA_1RG1LE_---0LF_0LD1LC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD1LA_1LG1RE_---0RF_0RD1RC_0LC0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_16 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0RA_1LE1RC_1LF---_0RA0LA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0LA_1RE1LC_1RF---_0LA0RA_0RF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_17 : ~halts (TM_from_str "1RB0RA_1RC1RB_0LD1RG_1RE0RD_1LF0LF_0RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_0RD1LG_1LE0LD_1RF0RF_0LC0RE_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_18 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_0LF0LE_1LD0LD_1RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LA_0RF0RE_1RD0RD_1LD1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_19 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0LB_1LC1LE_0RE0RF_1RB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0RB_1RC1RE_0LE0LF_1LB1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_20 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LB_1RA1LG_0RF---_1RC0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RB_1LA1RG_0LF---_1LC0LA_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RD0LB_---1LE_0RG0LF_1LA0LB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LD0RB_---1RE_0LG0RF_1RA0RB_1LF0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_22 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF0RA_1RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF0LA_1LD0LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6640_23 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF1RG_1RD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF1LG_1LD0LA_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6640_24 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RG_0LE0LA_1RF---_1LF0LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LG_0RE0RA_1LF---_1RF0RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
