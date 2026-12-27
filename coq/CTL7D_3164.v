(* CTL7D_3164.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3164) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1LD_1LE0LB_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RA1RD_1RE0RB_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF1LD_1LE---_0LC0LE_1LA1LB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1RF1RD_1RE---_0RC0RE_1RA1RB_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_02 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LA1LD_0RD1RE_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1RA1RD_0LD1LE_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_03 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD0LC_0RE1LF_---1RC_0LG0LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_1RD0RC_0LE1RF_---1LC_0RG0RE_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_04 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_0RD0LE_1LA0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_0LD0RE_1RA0RF_1RD0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3164_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RF_1RE0LA_1LF1LC_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LF_1LE0RA_1RF1RC_1LG1RF_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LC1RD_0RE0RB_1RF0LE_0LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0RC1LD_0LE0LB_1LF0RE_0RG---_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0LF_0LG0LE_1RB0LB_---0RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0RF_0RG0RE_1LB0RB_---0LA_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3164_08 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_0LE1LD_1LF0RF_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LE_0RE1RD_1RF0LF_0LG0RA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LE---_1LF0RA_0LG1LF_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RC_1RE---_1RF0LA_0RG1RF_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1LF_1RA1LE_1LD0LC_0RE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD1RF_1LA1RE_1RD0RC_0LE0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_11 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LB_0RE0RF_1RA1RD_1RG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RB_0LE0LF_1LA1LD_1LG0LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_12 : ~halts (TM_from_str "1RB1LB_0LC1LF_---0RD_0RE1RD_1LF0LB_1LG0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_---0LD_0LE1LD_1RF0RB_1RG0RE_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_13 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0RB_1RE0RG_0LB0LE_1LE1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0LB_1LE0LG_0RB0RE_1RE1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3164_14 : ~halts (TM_from_str "1RB1LB_0RC1LG_1RD0LA_1RE1LF_1LD0RA_0LC0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RG_1LD0RA_1LE1RF_1RD0LA_0RC0RD_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_15 : ~halts (TM_from_str "1RB1LB_0RC1RE_1RD1LD_1LA---_0RB0RF_1LB0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LE_1LD1RD_1RA---_0LB0LF_1RB0RG_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_16 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LG1LD_1RE0RF_1LA0RD_0RE0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RG1RD_1LE0LF_1RA0LD_0LE0RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_17 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LF_1RE1LD_1LA0RD_---1LG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RF_1LE1RD_1RA0LD_---1RG_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_18 : ~halts (TM_from_str "1RB1LB_1LC0LC_---1LD_0LE0LC_0LF1RE_1RG0RA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_---1RD_0RE0RC_0RF1LE_1LG0LA_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_19 : ~halts (TM_from_str "1RB1LB_1LC0LC_0LD0LB_1RD0RE_1RF0RG_0RA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_0RD0RB_1LD0LE_1LF0LG_0LA0RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_20 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE0LF_0RF1RF_0LA1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_---1RD_1LE0RF_0LF1LF_0RA1LE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF1LD_1LA1LC_1RA0LD_1LE0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RF1RD_1RA1RC_1LA0RD_1RE0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_22 : ~halts (TM_from_str "1RB1LB_1LC1LC_1LG0LD_1LE0LB_1RF1LE_1LA0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_1RG0RD_1RE0RB_1LF1RE_1RA0LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3164_23 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LA0RB_0LE1RF_1LC1LA_1RG0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1RA0LB_0RE1LF_1RC1RA_1LG0LD_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3164_24 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LC_0RE---_0LC1RF_1LA1RF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RC_0LE---_0RC1LF_1RA1LF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
