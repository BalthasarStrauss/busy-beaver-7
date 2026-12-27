(* CTL7D_4070.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4070) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_00 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1LF_1LE1RF_0RE0LA_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1RF_1RE1LF_0LE0RA_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA0RE_1RF1LE_1LD1LD_1LB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_1RA0LE_1LF1RE_1RD1RD_1RB0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RA_0LE0LC_1LF1LD_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LA_0RE0RC_1RF1RD_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_03 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RD_0LE1LA_1RC0LF_0RB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0LD_0RE1RA_1LC0RF_0LB0RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_04 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RB_0LE---_1LA0LD_0RG0RC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD1LB_0RE---_1RA0RD_0LG0LC_1RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_05 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_1LE---_1RG1LF_0LA1LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_1RE---_1LG1RF_0RA1RF_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4070_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_0LD0RB_1LE1RF_1LA0LC_---0RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_0RD0LB_1RE1LF_1RA0RC_---0LG_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE0RF_0LA1LF_0LD1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE0LF_0RA1RF_0RD1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_08 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_1LE0LF_0LA0RD_0RC0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LF_1RE0RF_0RA0LD_0LC0RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_09 : ~halts (TM_from_str "1RB0LB_1LB1RC_1LE1RD_1RC0RB_1LF1LE_0LA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB1LC_1RE1LD_1LC0LB_1RF1RE_0RA1RG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_10 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA1RE_0LE0RF_1RG---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA1LE_0RE0LF_1LG---_1RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_11 : ~halts (TM_from_str "1RB0LB_1LC0LG_---1LD_1RE0RF_0RF0RD_1LA0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_---1RD_1LE0LF_0LF0LD_1RA0RG_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_12 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LA1RD_---0RE_0RF1RE_1LC0RC_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_0RA1LD_---0LE_0LF1LE_1RC0LC_1LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1RE1LB_1RA0LC_0LG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1LE1RB_1LA0RC_0RG1RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF1LD_1LA0RF_1RF0RC_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF1RD_1RA0LF_1LF0LC_1LG1RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA0LA_1RB1RF_1RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_0LA0RA_1LB1LF_1LG1LD_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_16 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_0RE0LA_0RG1LA_1LD1RE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_---1RD_0LE0RA_0LG1RA_1RD1LE_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_17 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LD1RD_1RE0LA_1RC0RF_0RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RD1LD_1LE0RA_1LC0LF_0LB0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4070_18 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LA0RD_0LB1RE_1LA1RF_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_0RA0LD_0RB1LE_1RA1LF_0LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_19 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LA1LD_0LE---_0RF0LG_1LB1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1RA1RD_0RE---_0LF0RG_1RB1LG_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_20 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LE0RD_0LB1RC_1LA1LF_1LG---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1RE0LD_0RB1LC_1RA1RF_1RG---_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_21 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA1RA_1RE---_1LF0RC_1RA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA1LA_1LE---_1RF0LC_1LA0RG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_22 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA1RA_1RE---_1LF0RC_1RG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA1LA_1LE---_1RF0LC_1LG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_23 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD1LD_0LE1LG_0RA1RF_1RB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD1RD_0RE1RG_0LA1LF_1LB0LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4070_24 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_1LB1RE_1RC0RF_---0LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_1RB1LE_1LC0LF_---0RB_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
