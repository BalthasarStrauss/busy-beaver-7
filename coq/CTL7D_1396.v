(* CTL7D_1396.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1396) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LF1RD_0RB0LE_---0RC_0LG0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RF1LD_0LB0RE_---0LC_0RG0LG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_01 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RD0LB_---0LE_1RF0LE_1RG1LA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LD0RB_---0RE_1LF0RE_1LG1RA_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_02 : ~halts (TM_from_str "1RB0RC_1LC1LC_1RF0LD_1LE---_0LC0LG_0RA1LA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RC_1LF0RD_1RE---_0RC0RG_0LA1RA_1RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC0LE_0LF0LB_0RC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC0RE_0RF0RB_0LC1RG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1396_04 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RF0LD_1LE0LC_0LB1LA_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LF0RD_1RE0RC_0RB1RA_1LA0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LA0RD_0LF1LB_1RF0LE_1RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RA0LD_0RF1RB_1LF0RE_1LG1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LA0RD_1RA1LB_1RF0LE_1RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RA0LD_1LA1RB_1LF0RE_1LG1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD1RA_1LE1LC_0RF0LD_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD1LA_1RE1RC_0LF0RD_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_08 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RG1LD_1RE0LC_---1RB_1RA0LA_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LG1RD_1LE0RC_---1LB_1LA0RA_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_09 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_0LG0LE_0RF1LE_1RA0LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_0RG0RE_0LF1RE_1LA0RD_0LB0RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_10 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1RF_1RE1LB_1LD0RB_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD1LF_1LE1RB_1RD0LB_0RD0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_11 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD0LG_1LE1RE_0LF---_1RC1LA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0LD0RG_1RE1LE_0RF---_1LC1RA_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_12 : ~halts (TM_from_str "1RB0RC_1RC0RD_0RD0RA_1LE0LF_1LB0RF_0LD1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_0LD0LA_1RE0RF_1RB0LF_0RD1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1396_13 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD0LF_1LE0RC_1LA0LE_1RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1LD0RF_1RE0LC_1RA0RE_1LA0RG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_14 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_0LG0LE_1LF0LE_1LA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD1LA_0RG0RE_1RF0RE_1RA1RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_15 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RE_0LE1LD_1RF1LB_1RC0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RG_0RD0LE_0RE1RD_1LF1RB_1LC0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_16 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0RC_1RE0LG_1LF0LF_1LA1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD0LC_1LE0RG_1RF0RF_1RA1RE_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_17 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1RA_1RE0LD_0LA1LF_1LD1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1LA_1LE0RD_0RA1RF_1RD1RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_18 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0LF_1LE1RA_1RG1LA_0LE---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_1LD0RF_1RE1LA_1LG1RA_0RE---_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_19 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1RC0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_20 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA0LE_1RC0LD_1RF1LE_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA0RE_1LC0RD_1LF1RE_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_21 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LF_1RE1LE_1RF1LD_0LG0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RF_1LE1RE_1LF1RD_0RG0LA_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_22 : ~halts (TM_from_str "1RB0RD_0RC0RF_0RD0LE_1LE1RA_1LC1LD_0RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_0LD0RE_1RE1LA_1RC1RD_0LG0RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_23 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1LC_1RE0LF_---0RF_1RG1LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1RC_1LE0RF_---0LF_1LG1RD_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1396_24 : ~halts (TM_from_str "1RB0RD_0RC1LF_1RD---_1RE0RA_0LB0LE_1LE1LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_1LD---_1LE0LA_0RB0RE_1RE1RG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
