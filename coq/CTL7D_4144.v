(* CTL7D_4144.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4144) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_00 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RC_0LE0LG_1LA---_0LE0RB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LC_0RE0RG_1RA---_0RE0LB_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_01 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0LG_1LE1LD_0RA0LC_1RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0RG_1RE1RD_0LA0RC_1LG1RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_02 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_1LE0LE_1LA0LD_0RD0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_1RE0RE_1RA0RD_0LD0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4144_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RE_1RF1RE_1LA0LF_1LE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LE_1LF1LE_1RA0RF_1RE0RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_04 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RG_1LB1RD_1LB0LA_0RB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LG_1RB1LD_1RB0RA_0LB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_05 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1RF0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1LF0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_06 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0LF_1RE0RC_0LB1RG_1LC0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0RF_1LE0LC_0RB1LG_1RC0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD---_1LE0RA_1LA0RD_1RD0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD---_1RE0LA_1RA0LD_1LD0RE_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1LA_0RE---_1RF0RF_0LG0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1RA_0LE---_1LF0LF_0RG0LA_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4144_09 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0LB_1RE1RF_1LC0LD_1RC---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0RB_1LE1LF_1RC0RD_1LC---_0RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_10 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LC0RB_0LE1LD_1LF0LD_0LA1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RC0LB_0RE1RD_1RF0RD_0RA1RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_11 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD0RG_1LD1RE_0LG0RB_1LE---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD0LG_1RD1LE_0RG0LB_1RE---_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_12 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LD_0RE1LG_1LA0LB_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0RD_0LE1RG_1RA0RB_1LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_13 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RD_0LE0LA_1LF1LE_0RB0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LD_0RE0RA_1RF1RE_0LB0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_14 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD0LC_0LE0LB_0RA1RF_0LC---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD0RC_0RE0RB_0LA1LF_0RC---_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_15 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1LD_1RE0LA_0LC0RC_0RB1RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LF1RD_1LE0RA_0RC0LC_0LB1LD_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4144_16 : ~halts (TM_from_str "1RB1LG_1LC0RD_---1LD_1LE1RF_1LA0LA_0RC1RB_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---1RD_1RE1LF_1RA0RA_0LC1LB_0RG1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_17 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_1LB0RE_1RF1LA_0LB0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RB_1RB0LE_1LF1RA_0RB0LB_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_18 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_0LE0LC_1RE0RF_1LB1RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_0RE0RC_1LE0LF_1RB1LF_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_19 : ~halts (TM_from_str "1RB1LG_1LC1LB_1LD0LC_1RE1RG_---0RF_1RA0LG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1RD0RC_1LE1LG_---0LF_1LA0RG_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_20 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RE1LD_0LE0LA_1RF0LE_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LE1RD_0RE0RA_1LF0RE_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4144_21 : ~halts (TM_from_str "1RB1LG_1LC1RC_---0RD_0LB1RE_1LF1RB_1RG1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_---0LD_0RB1LE_1RF1LB_1LG1RG_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_22 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD---_1RF1LB_1RD0LD_1LA0LG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD---_1LF1RB_1LD0RD_1RA0RG_1LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_23 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RG_0LE---_1RF1LE_0RB1RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0LG_0RE---_1LF1RE_0LB1LA_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4144_24 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0RE_1LB---_1LD0RG_1LA1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0LE_1RB---_1RD0LG_1RA1LF_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
