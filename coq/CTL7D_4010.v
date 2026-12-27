(* CTL7D_4010.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4010) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_00 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LA_1LA1RC_1RG0RF_1RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RA_1RA1LC_1LG0LF_1LB0RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_01 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RF_1LE0RG_1LA1RF_1LA0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0LF_1RE0LG_1RA1LF_1RA0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_02 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RA0LB_1LA1LG_1LD1RF_0RE0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0LA0RB_1RA1RG_1RD1LF_0LE0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_03 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE1LD_0LC1LA_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LE1RD_0RC1RA_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0LD_1RE0LA_0RC1RD_1LF1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LB0RD_1LE0RA_0LC1LD_1RF1LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_05 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RE0RD_0RF1LE_1RB1RG_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1LE0LD_0LF1RE_1LB1LG_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4010_06 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RE0LD_1RE1LE_1LA0RF_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LE0RD_1LE1RE_1RA0LF_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_07 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RD0LC_1LE0RB_---0LF_0LB0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LD0RC_1RE0LB_---0RF_0RB0RG_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_08 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_0RE1LF_1LA1RE_1LG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_0LE1RF_1RA1LE_1RG0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_09 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_0RB0RF_1RG1LF_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RA0RA_0LB0LF_1LG1RF_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_0RB0RF_1RG1LF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RA0RA_0LB0LF_1LG1RF_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1RD_1LA0LA_0RF1RE_0LA1RG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1LD_1RA0RA_0LF1LE_0RA1LG_0LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LG0RA_1RE0LE_0RB1LF_---0LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RG0LA_1LE0RE_0LB1RF_---0RD_0LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RD0RA_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LD0LA_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LD0RG_1RF1LB_1LD1LC_---1RA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RD0LG_1LF1RB_1RD1RC_---1LA_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_15 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_16 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0LF_1RE0RG_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0RF_1LE0LG_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4010_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1RE1RB_1LA1RF_0LF1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1LE1LB_1RA1LF_0RF1RB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_0LF0LA_1LG0RD_0LC0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1RE_0RF0RA_1RG0LD_0RC0LC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_19 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RF_1RA0LE_0LD1RG_0LD1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LF_1LA0RE_0RD1LG_0RD1LE_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_20 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LC0LA_1LF0RF_1LG0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RC0RA_1RF0LF_1RG0LC_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4010_21 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RF_1LE0LA_1LA1RE_1RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LF_1RE0RA_1RA1LE_1LE1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA---_1LG1LE_0RE1LC_1RD1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA---_1RG1RE_0LE1RC_1LD1LG_0LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_23 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0LE_0LF0LC_0LD0RG_1RA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0RE_0RF0RC_0RD0LG_1LA1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4010_24 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_1LA1LE_1LF0LA_1RB1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_1RA1RE_1RF0RA_1LB1RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
