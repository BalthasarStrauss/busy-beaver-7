(* CTL7D_1404.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1404) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0RG_1LA---_1RF0LF_0LA1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0LG_1RA---_1LF0RF_0RA1RF_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_01 : ~halts (TM_from_str "1RB1LA_1LA0LC_0RF1RD_0LE1RC_1RA0LC_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_0LF1LD_0RE1LC_1LA0RC_1LG0RB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE1RF_1LA0LF_---1LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE1LF_1RA0RF_---1RG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0LG_1LF1RE_1RA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0RG_1RF1LE_1LA0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RA1RE_---1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LA1LE_---1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1404_06 : ~halts (TM_from_str "1RB1LA_1LC0RE_---0LD_1LE0LA_0RF0RG_1RD1RA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_---0RD_1RE0RA_0LF0LG_1LD1LA_1LC1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_07 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RE0LD_1LA0LG_1RF1LA_1LF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LE0RD_1RA0RG_1LF1RA_1RF1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_08 : ~halts (TM_from_str "1RB1LA_1LC1LC_---0LD_1RE0LG_0RF1LA_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_---0RD_1LE0RG_0LF1RA_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LF1RD_0RC1LE_---1RB_1LA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RF1LD_0LC1RE_---1LB_1RA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_10 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LF0LD_1RE1LD_1LA0RB_1RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_1RF0RD_1LE1RD_1RA0LB_1LB0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_---1LD_1RE0RG_0LD0RA_0LA1RD_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---1RD_1LE0LG_0RD0LA_0RA1LD_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1404_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LA0RD_1RC0LE_1LD0RG_1LE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0RA0LD_1LC0RE_1RD0LG_1RE---_0RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LA1LD_1RE0LC_0RG1RB_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0RA1RD_1LE0RC_0LG1LB_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RF0LD_1RE0LA_0RC---_0RB1LD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_1LF0RD_1LE0RA_0LC---_0LB1RD_0RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_15 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_0RF0LA_0RD0RA_0LB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_0LF0RA_0LD0LA_0RB1LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_16 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1LA0LF_1LG1LD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---0RE_1RA0RF_1RG1RD_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_17 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD1LC_1RE1LF_1LC0LF_---1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD1RC_1LE1RF_1RC0RF_---1RG_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_18 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LG_---0LE_1RE1LF_1LG0LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0RG_---0RE_1LE1RF_1RG0RD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_19 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB1LA_1LB1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_0RB1RA_1RB1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_20 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RG_---1LE_1RD0LF_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LG_---1RE_1LD0RF_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_21 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0LA_0LE0RG_1LF1RE_1LC0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1LD0RA_0RE0LG_1RF1LE_1RC0RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1404_22 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RF1LD_1RE1LA_---1RF_1RG1RE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LF1RD_1LE1RA_---1LF_1LG1LE_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_23 : ~halts (TM_from_str "1RB1LB_0LC0RD_0RF0LD_0RE0LE_1RF0LA_1RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_0LF0RD_0LE0RE_1LF0RA_1LG---_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1404_24 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RB1LD_1LC0RA_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LB1RD_1RC0LA_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
