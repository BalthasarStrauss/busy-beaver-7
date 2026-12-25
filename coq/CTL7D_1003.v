(* CTL7D_1003.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1003) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1003_00 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_1RE0LA_---0RF_1LF1RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LG_1LE0RA_---0LF_1RF1LA_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_01 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0RD_1LE0RG_0LF0LE_0RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0LD_1RE0LG_0RF0RE_0LA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1003_02 : ~halts (TM_from_str "1RB1LD_0RC1RG_0LD1RG_1RE1RF_1LA0RD_0RC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_0RD1LG_1LE1LF_1RA0LD_0LC0RF_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_03 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0RC_1LE1LA_1LF0LD_0LB---_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0LC_1RE1RA_1RF0RD_0RB---_0RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0LA_1LE1LE_0RC1LF_1LA0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0RA_1RE1RE_0LC1RF_1RA0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_05 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RD_1LE0LA_1LA1LF_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LD_1RE0RA_1RA1RF_1RA0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_06 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RE_0LA1LA_0LE1RF_1RC0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LE_0RA1RA_0RE1LF_1LC0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_07 : ~halts (TM_from_str "1RB1LD_1LB0RC_0LC0LD_1LE0RA_1RF0LD_1LD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_0RC0RD_1RE0LA_1LF0RD_1RD0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_08 : ~halts (TM_from_str "1RB1LD_1LB1LC_0LD0LC_0RE0LA_1RF0RB_1RC0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_0RD0RC_0LE0RA_1LF0LB_1LC0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_09 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA1RC_1RE0LA_0RD0RF_1RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_1RA1LC_1LE0RA_0LD0LF_1LG1LC_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_10 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA1RC_1RE0LA_1LC0RF_1RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_1RA1LC_1LE0RA_1RC0LF_1LG1LC_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1003_11 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_0LC1RG_0LF1LC_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_0RC1LG_0RF1RC_1LG1RG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_12 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RF0RD_1RE1LF_1LD0RA_0LA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0LF0LD_1LE1RF_1RD0LA_0RA0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_13 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RF0RD_1RE1LF_1RF0RA_0LA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0LF0LD_1LE1RF_1LF0LA_0RA0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_14 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RG1LA_1LE0RE_1RF0LG_---0RC_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0LG1RA_1RE0LE_1LF0RG_---0LC_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_15 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RE0LD_1RF1LA_0RB---_1RF0RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1LE0RD_1LF1RA_0LB---_1LF0LG_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_16 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RG1RD_1LE0RD_1LF1RE_1LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1LG1LD_1RE0LD_1RF1LE_1RA0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_17 : ~halts (TM_from_str "1RB1LD_1LC---_---0RA_0LE0RE_1RF0LF_1RG1LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_---0LA_0RE0LE_1LF0RF_1LG1RC_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_18 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0LD_1LE0LG_1LC0LA_0RG1RF_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0LF0RD_1RE0RG_1RC0RA_0LG1LF_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_19 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0LD_1LE1RF_1LC0LE_0RA1RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0LF0RD_1RE1LF_1RC0RE_0LA1LG_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_20 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_0LG1LE_1LF0LA_0RC1RF_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RA1LC_0RG1RE_1RF0RA_0LC1LF_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_21 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LG0LE_1LA0RF_1RE1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RG0RE_1RA0LF_1LE1LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_22 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LG1LE_1LA0RF_1RE1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RG1RE_1RA0LF_1LE1LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_23 : ~halts (TM_from_str "1RB1LD_1LC---_1LG0LD_1LE0LA_0RF1LC_1RA1RC_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RG0RD_1RE0RA_0LF1RC_1LA1LC_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1003_24 : ~halts (TM_from_str "1RB1LD_1LC---_1RA0LB_0LA0LE_1LF0RF_1RG0RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LA0RB_0RA0RE_1RF0LF_1LG0LD_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
