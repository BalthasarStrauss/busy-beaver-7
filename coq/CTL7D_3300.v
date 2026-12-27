(* CTL7D_3300.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3300) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_00 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1LF_1RA1LE_---0RC_0LG1RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1RC_1LD1RF_1LA1RE_---0LC_0RG1LB_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_01 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA0LD_0RE---_1LF0RE_0LG0LF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA0RD_0LE---_1RF0LE_0RG0RF_1RA1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RC1LA_1RE0LG_1RB1LF_---0LD_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1LC1RA_1LE0RG_1LB1RF_---0RD_1RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1LC_1RB1LF_1RG1LA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1RE1RC_1LB1RF_1LG1RA_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3300_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LG1RD_1LE0RA_---0LF_1RC1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RG1LD_1RE0LA_---0RF_1LC1RB_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_05 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA1RD_1RC---_0RB1LF_1LA0LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA1LD_1LC---_0LB1RF_1RA0RA_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LC_1LE0LG_1RB0LF_1LE0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RC_1RE0RG_1LB0RF_1RE0RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_0LA1LG_1LA1LC_1RE0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_0RA1RG_1RA1RC_1LE0RB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LD_1LE1LA_1RF1LE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RD_1RE1RA_1LF1RE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_1LD1LE_1LB0LG_1RE0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD1LF_1RD1RE_1RB0RG_1LE0LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RD_1LA---_0RD1LA_0LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0LD_1RA---_0LD1RA_0RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA0LC_1RF1RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RE_0RC---_1RA0RC_1LF1LG_0LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_13 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LE1LA_1LF0LC_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RA_1RE1RA_1RF0RC_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_14 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LC_1LE1LA_1LF0LG_1LA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RC_1RE1RA_1RF0RG_1RA1RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_15 : ~halts (TM_from_str "1RB0LE_1LB1RC_0LF0RD_1LE1RG_1LA0LA_---0RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0RF0LD_1RE1LG_1RA0RA_---0LA_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_16 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_17 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LE1RD_1RC0RD_1LD1LA_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1RE1LD_1LC0LD_1RD1RA_---1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RG1LD_1RE---_1LA0RF_0LG1RE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LG1RD_1LE---_1RA0LF_0RG1LE_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_1RG---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_1LG---_1RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3300_20 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_1RD1LE_0LA0LF_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_1LD1RE_0RA0RF_1LA1RG_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_21 : ~halts (TM_from_str "1RB0LE_1LC0RC_---1RD_1RF1LA_1RD0LD_1LG1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_---1LD_1LF1RA_1LD0RD_1RG1RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_22 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1RB_1LB1RE_1RC1LG_1RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1LB_1RB1LE_1LC1RG_1LE1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3300_23 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RE_1LA0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LE_1RA0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3300_24 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RF0LD_1LE1LB_1RC1LA_0RG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0LF0RD_1RE1RB_1LC1RA_0LG1LE_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
