(* CTL7D_5986.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5986) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RF1LA_0LA1LA_1LG0LC_0RG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LF1RA_0RA1RA_1RG0RC_0LG---_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LD0LD_0RE0LC_1LF0RA_1RF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1RD0RD_0LE0RC_1RF0LA_1LF0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5986_02 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LE0LD_0RB0LC_0RF0LG_1RB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_0RE0RD_0LB0RC_0LF0RG_1LB1LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_03 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LA0LD_1LE0LF_1LF0LG_0LC0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1RA0RD_1RE0RF_1RF0RG_0RC0LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA0RB_0RB1RF_0LF---_1LG0LC_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA0LB_0LB1LF_0RF---_1RG0RC_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5986_05 : ~halts (TM_from_str "1RB1LE_1RC0LB_0RD1RG_1LE0RF_1LB1LC_0LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_0LD1LG_1RE0LF_1RB1RC_0RA1LE_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0LC_0RE---_0RF0LG_1LF0LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0RC_0LE---_0LF0RG_1RF0RG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD---_0LD1RA_0RC0RF_1LG0RE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD---_0RD1LA_0LC0LF_1RG0LE_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_0RE0LA_0LF0RG_0RA---_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LA_0LE0RA_0RF0LG_0LA---_0LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5986_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LC_1LA0RB_1LG1LF_0LC1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0RC_1RA0LB_1RG1RF_0RC1LB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1LA_1LC1RD_0LG1RD_0RB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1RA_1RC1LD_0RG1LD_0LB0RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB0LG_0LA0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LB_1RB0RG_0RA0RE_0RB0RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD1LE_0LD1RA_1LB0RF_---0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD1RE_0RD1LA_1RB0LF_---0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RB_1RE1RG_1LA---_0LF1RD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD0LB_1LE1LG_1RA---_0RF1LD_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_14 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD---_1RE1RD_1LA0RD_0LE0LF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD---_1LE1LD_1RA0LD_0RE0RF_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_15 : ~halts (TM_from_str "1RB1LF_1LC---_0RE0LD_1RC0LG_1LA1RE_0RD0LA_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LE0RD_1LC0RG_1RA1LE_0LD0RA_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_16 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA0LD_1LE---_0LB0LC_0RG0LF_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA0RD_1RE---_0RB0RC_0LG0RF_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_17 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1RA_1LA0RE_0LG---_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1LA_1RA0LE_0RG---_1LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_18 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE0LD_0RA1RB_0LC0LF_0LG---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RE0RD_0LA1LB_0RC0RF_0RG---_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_19 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RD1LA_1RE1RF_1LA0RE_0LA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_0LD1RA_1LE1LF_1RA0LE_0RA1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_20 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA1LD_0RB1RE_0LA0LE_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA1RD_0LB1LE_0RA0RE_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_21 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RD_---1RE_0LA1RA_0RG0LF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LD_---1LE_0RA1LA_0LG0RF_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_22 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD0LD_0RE0LC_1RA0RG_1RE0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RD0RD_0LE0RC_1LA0LG_1LE0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5986_23 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF1LD_1LA---_0RG0LA_0LC0RB_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF1RD_1RA---_0LG0RA_0RC0LB_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5986_24 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LC0RD_1LE0RA_1LF0LE_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RC0LD_1RE0LA_1RF0RE_1LG1RE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
