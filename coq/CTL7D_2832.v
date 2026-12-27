(* CTL7D_2832.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2832) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_1LA1LG_0LF0LD_1LC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_1RA1RG_0RF0RD_1RC1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_01 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RE_0RA1LC_0RF0LA_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LE_0LA1RC_0LF0RA_1RF1RG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA0RC_0LA1LF_0LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA0LC_0RA1RF_0RG1LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1RB_1RE1LF_1LA1RF_---0LA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1LB_1LE1RF_1RA1LF_---0RA_1RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1RB_1RE1LF_1LA1RF_---0LA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1LB_1LE1RF_1RA1LF_---0RA_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2832_05 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD0LB_1RA0RD_0LA0RF_---1RD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD0RB_1LA0LD_0RA0LF_---1LD_0LE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD1LC_1RB0LG_0LF1LF_0LB1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD1RC_1LB0RG_0RF1RF_0RB1LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_0LG1LA_0LF0LD_1LA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1RD1LC_0RG1RA_0RF0RD_1RA0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LC0LD_1RE1LD_0RF1LC_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RC0RD_1LE1RD_0LF1RC_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD1LC_1RA0LD_0RD1RE_0RG0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD1RC_1LA0RD_0LD1LE_0LG0LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD0LD_1LB0LA_0RF0LD_0RA1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD0RD_1RB0RA_0LF0RD_0LA1LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2832_11 : ~halts (TM_from_str "1RB1LE_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_0LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD---_1LA0RG_1LF1RB_0LB0RA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD---_1RA0LG_1RF1LB_0RB0LA_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_14 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1RB_1RE1LB_1LA1RF_1RG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_0LD1LB_1LE1RB_1RA1LF_1LG0RA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_15 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RF_1RC1LE_---0LF_1LG1LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LF_1LC1RE_---0RF_1RG1RD_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_16 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RG_1LF1LA_0LD---_1LA1LD_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LG_1RF1RA_0RD---_1RA1RD_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_17 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_1RB0LA_0LA1RF_0RG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_1LB0RA_0RA1LF_0LG1RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_18 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RD_0RG1LE_0LA1LF_0RC1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LD_0LG1RE_0RA1RF_0LC1RA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2832_19 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1RE_0LE---_1LF0LA_1RG1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD1LE_0RE---_1RF0RA_1LG1RA_1RF1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_20 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_0LF1LE_1LA0LF_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_0RF1RE_1RA0RF_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_22 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_---0LA_0LF0LC_1LB1LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_---0RA_0RF0RC_1RB1RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_23 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA0RF_1RG0LC_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA0LF_1LG0RC_1RC1RE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2832_24 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
