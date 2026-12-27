(* CTL7D_2441.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2441) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_00 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1RC_0LE0RA_1LA0LF_1LE1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1LC_0RE0LA_1RA0RF_1RE1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_01 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LD1LD_1RA1LB_1RF---_1RA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1RD1RD_1LA1RB_1LF---_1LA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RA1LD_1LE0LA_0RF0LD_1RB1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1LA1RD_1RE0RA_0LF0RD_1LB1RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RC1LD_1LE0LF_1RA0LD_1LD0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1LC1RD_1RE0RF_1LA0RD_1RD0LC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_04 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RG_1LE1LA_1LF0LE_1LG1LD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LG_1RE1RA_1RF0RE_1RG1RD_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2441_05 : ~halts (TM_from_str "1RB0RE_0RC0LC_1RD1RF_1LE0RG_0LF0LD_1RB1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1LD1LF_1RE0LG_0RF0RD_1LB1RA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_06 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD0LG_1LE0LC_1RF0LD_0LA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD0RG_1RE0RC_1LF0RD_0RA0LB_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_07 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0RB_0LE0LG_1LA1LF_1LD---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0LB_0RE0RG_1RA1RF_1RD---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_08 : ~halts (TM_from_str "1RB0RE_1LB1RC_1RF1LD_---0LE_1RC0LC_1LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_1LF1RD_---0RE_1LC0RC_1RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_09 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LE0LD_0LB1LD_0RF0LG_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RE0RD_0RB1RD_0LF0RG_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_10 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LE0LD_1LB1RG_1RF1RD_0LD0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RE0RD_1RB1LG_1LF1LD_0RD0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD1LB_1RF0LE_1LD0LG_1RA0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0LD1RB_1LF0RE_1RD0RG_1LA0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RA1LA_---1RF_1RG0LB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LA1RA_---1LF_1LG0RB_1LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RC0LD_1LE1RB_1LF0LB_1RF0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LC0RD_1RE1LB_1RF0RB_1LF0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE0LF_1RA0LD_1LD0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD0RD_1RE0RF_1LA0RD_1RD0RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2441_15 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LE0LD_0LB1LD_1RF0RG_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0RE0RD_0RB1RD_1LF0LG_1LA0RA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_16 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LB1LE_1LD1RA_0LG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_1RB1RE_1RD1LA_0RG1LD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_17 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_1LE1RD_1RF0LE_0RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_1RE1LD_1LF0RE_0LA0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF0LD_0LB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF0RD_0RB0RE_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LF0RF_0LG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RF0LF_0RG0LC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1RD_1LD0LE_1RA0LF_1LE1RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_---1LD_1RD0RE_1LA0RF_1RE1LG_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_21 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1RB_0RA1LC_0RC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1LE1LB_0LA1RC_0LC0LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE0LC_1RA1LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1LE0RC_1LA1RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0LB_1RF---_0RG1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0RB_1LF---_0LG1LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2441_24 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_1LE0RG_1RE1LC_0LA0LC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RF_1RE0LG_1LE1RC_0RA0RC_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
