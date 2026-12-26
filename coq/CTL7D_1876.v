(* CTL7D_1876.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1876) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_00 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE0LD_0LB---_1RF0LF_0RG0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE0RD_0RB---_1LF0RF_0LG0LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_01 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE0LD_0LB1RF_1RA0LF_0RG---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE0RD_0RB1LF_1LA0RF_0LG---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_02 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC1LD_1LE---_0RF0LA_0RA1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC1RD_1RE---_0LF0RA_0LA1LG_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_03 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LD_1LC1LE_0LC1LA_1RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD0RD_1RC1RE_0RC1RA_1LA1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_04 : ~halts (TM_from_str "1RB0RA_1LB0RC_0LC0LD_1LE1RD_1RF0LA_1LC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_0RC0RD_1RE1LD_1LF0RA_1RC0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_05 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RD0LB_1RA1RA_0RC1LF_1LF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LD0RB_1LA1LA_0LC1RF_1RF1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RG1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RE0LD_1RC0LB_1RA0LF_1LG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_0LE0RD_1LC0RB_1LA0RF_1RG---_1LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_08 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RE_---0LC_1LF1RC_1LG1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD0LE_---0RC_1RF1LC_1RG1LA_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1876_09 : ~halts (TM_from_str "1RB0RA_1RC1LB_0RD0RG_1RE1RF_1LF1LE_1RA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_0LD0LG_1LE1LF_1RF1RE_1LA0RE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_10 : ~halts (TM_from_str "1RB0RB_0LC1RB_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LB_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_11 : ~halts (TM_from_str "1RB0RB_0RC0RD_0RD---_0LE1LD_1RF0LF_1RG1LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_0LD---_0RE1RD_1LF0RF_1LG1RB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_12 : ~halts (TM_from_str "1RB0RB_0RC1LB_0LD1LE_1LA1RF_1RF0LF_0RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RB_0RD1RE_1RA1LF_1LF0RF_0LD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_13 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RD0LB_---1RA_1LB1RF_0RE0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LD0RB_---1LA_1RB1LF_0LE0LG_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_14 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RE0LD_1RA1LB_0LD0RF_1RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1LE0RD_1LA1RB_0RD0LF_1LD1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LG0LD_1LE0RA_1LF1LG_0LC---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RG0RD_1RE0LA_1RF1RG_0RC---_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_16 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA1LD_1LE1LG_0LF0LC_0RC---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA1RD_1RE1RG_0RF0RC_0LC---_1RD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_17 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0LD_0RB1LC_0RA1LD_1RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0RD_0LB1RC_0LA1RD_1LG1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_18 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD1RA_1LE1LE_0LA0LF_1LG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD1LA_1RE1RE_0RA0RF_1RG0RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_19 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LF1LA_1RA1RE_0RB---_0LG0LA_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RF1RA_1LA1LE_0LB---_0RG0RA_0LG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1876_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LC_0LB0LE_0RF0LA_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0LD0RC_0RB0RE_0LF0RA_1LG---_0LA1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_21 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LB0LD_1RE1LD_0RA1LC_0RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RB0RD_1LE1RD_0LA1RC_0LG1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_22 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE1RD_1LA0RC_0LA1LA_0LA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE1LD_1RA0LC_0RA1RA_0RA0RG_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1876_23 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0LF_1RF1RE_0RA---_0LG0RD_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0RF_1LF1LE_0LA---_0RG0LD_1LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1876_24 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RA_0RB0LE_0LA0LF_0RG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LA_0LB0RE_0RA0RF_0LG0RD_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
