(* CTL7D_1441.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1441) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE1RF_1LF1RD_1LC0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE1LF_1RF1LD_1RC0LG_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_01 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB0LA_0RD1RE_0RF---_1RG0LA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB0RA_0LD1LE_0LF---_1LG0RA_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_02 : ~halts (TM_from_str "1RB0LC_1LA0LF_1LD0LB_1RE1LD_1LB0RD_0LG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1RD0RB_1LE1RD_1RB0LD_0RG1LB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_03 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1LF_0LE0LF_1RA---_1RC0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0LD1RF_0RE0RF_1LA---_1LC0RG_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA0LE_1RA1RF_1LC0LA_0RG---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA0RE_1LA1LF_1RC0RA_0LG---_0RD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_1RE1LA_1LG1LB_---1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RD_1LE1RA_1RG1RB_---1LD_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_06 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LA_1LD0RE_---1LB_1RC1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RA_1RD0LE_---1RB_1LC1LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_07 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD0LA_1RE0RA_1LA1RF_0RG---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RG_1LD0RA_1LE0LA_1RA1LF_0LG---_0LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_08 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1RF_0RE1LC_0RB1LF_0RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_0RD1LF_0LE1RC_0LB1RF_0LB0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LE_0RC1RF_1LA1LC_0RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RE_0LC1LF_1RA1RC_0LG1RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1441_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1LA1LF_1LE0RF_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RC_1RA1RF_1RE0LF_1LG0LA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RG_0RD0LB_0RE1RF_0RA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1LG_0LD0RB_0LE1LF_0LA1LC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RG_0RF0RC_1RD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LG_0LF0LC_1LD1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0LD1RE_1RB---_1RG0RC_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0RD1LE_1LB---_1LG0LC_0RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_14 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD1LC_1RE1LA_1LA0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD1RC_1LE1RA_1RA0LF_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_15 : ~halts (TM_from_str "1RB0LC_1LC---_1RF0RD_1RG0LE_1LF0LF_1LD1LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LF0LD_1LG0RE_1RF0RF_1RD1RF_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1441_16 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF1LD_1LE1LF_0RB1LA_0RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF1RD_1RE1RF_0LB1RA_0LG---_1LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_17 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG0LD_1LE1LA_0LF0LB_1LA---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG0RD_1RE1RA_0RF0RB_1RA---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_18 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA0LF_1RA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA0RF_1LA1RG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1441_19 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA1LD_1LE1LD_1RF1RA_---1RG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA1RD_1RE1RD_1LF1LA_---1LG_0RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_20 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_0LF0RD_1RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_0RF0LD_1LC1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LG0LD_0RA1LF_1RA0LF_1LE1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RG0RD_0LA1RF_1LA0RF_1RE1RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---1RF_0RG0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD1RC_1RA1LD_---1LF_0LG0RE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_23 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1RE1LA_---0LF_0RD0LG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1LE1RA_---0RF_0LD0RG_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1441_24 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC1LC_0RA0LC_1RG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC1RC_0LA0RC_1LG1LB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
