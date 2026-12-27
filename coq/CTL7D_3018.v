(* CTL7D_3018.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3018) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_---1RD_1LA0LA_1RC1LD_0RG1RB_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---1LD_1RA0RA_1LC1RD_0LG1LB_1RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RA1RD_1RB1LA_1RF1LA_---0LE_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LA1LD_1LB1RA_1LF1RA_---0RE_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_02 : ~halts (TM_from_str "1RB1LE_1LC1LD_1RE0RD_1LG0LB_0LF0RC_---1LA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RD_1LE0LD_1RG0RB_0RF0LC_---1RA_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RG0LD_0LE---_1LA0RC_1RE0LB_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1LG0RD_0RE---_1RA0LC_1LE0RB_1LE0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RD1RC_1LA1RF_0LA1LA_1RG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LD1LC_1RA1LF_0RA1RA_1LG0LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RF0RB_1LA1RC_1LC0LG_---1LD_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LF0LB_1RA1LC_1RC0RG_---1RD_1RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_06 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD---_1RG1RA_0LF0LF_1LD0LE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD---_1LG1LA_0RF0RF_1RD0RE_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3018_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0LA_1RE---_1RF0LG_1LG1RF_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0RA_1LE---_1LF0RG_1RG1LF_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_---0LA_1RB0LF_1LG0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_---0RA_1LB0RF_1RG0RD_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_09 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LC1LD_0RD1LE_1RF0LG_---0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RC1RD_0LD1RE_1LF0RG_---0LE_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_10 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_1RB0LA_1RF1LE_1RG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_1LB0RA_1LF1RE_1LG1RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3018_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RG_1RE0RB_1LA0LE_1LE1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LG_1LE0LB_1RA0RE_1RE1RC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_12 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_0LE0LD_0RB1LA_1LF1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LG_0RE0RD_0LB1RA_1RF1RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_13 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RG_1RE0LD_1LF0RC_0LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LG_1LE0RD_1RF0LC_0RC0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3018_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LC0LB_0RE---_0LA1RF_0RG0LA_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RC0RB_0LE---_0RA1LF_0LG0RA_0LB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_15 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RD_1LD1RA_0RB0LA_0RG1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LD_1RD1LA_0LB0RA_0LG1LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_16 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_17 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RG_1LE0RE_1LA0LA_0LE0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1LG_1RE0LE_1RA0RA_0RE0RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_18 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE1LA_1LC1RD_1RD0LE_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RE1RA_1RC1LD_1LD0RE_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_19 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LF1LA_1RE0LG_1RC0RE_1LD1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RF1RA_1LE0RG_1LC0LE_1RD1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_20 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_21 : ~halts (TM_from_str "1RB1LF_0LC1LC_0LD1LC_1RE0LE_1RA0LF_---0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0RD1RC_1LE0RE_1LA0RF_---0LG_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_22 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC1RB_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC1LB_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_23 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RB_1LE0LE_0LA0LF_1LG---_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LB_1RE0RE_0RA0RF_1RG---_0LG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3018_24 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD---_1LE0LE_1RB0LD_1RF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD---_1RE0RE_1LB0RD_1LF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
