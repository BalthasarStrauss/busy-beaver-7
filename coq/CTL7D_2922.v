(* CTL7D_2922.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2922) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_00 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD---_1LE1RE_1RG1RF_1LA0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD---_1RE1LE_1LG1LF_1RA0RF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_01 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD1LF_1LB1RE_0RA1LA_0RG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD1RF_1RB1LE_0LA1RA_0LG1LF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD0RF_1LE1RD_0LA1LE_0LG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0RD0LF_1RE1LD_0RA1RE_0RG0LE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_03 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LE_0LA1LD_---0RA_0LG0RD_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RE_0RA1RD_---0LA_0RG0LD_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_04 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1LC_1RE0LD_1LE1RF_---0RB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD1RC_1LE0RD_1RE1LF_---0LB_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_05 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0RG_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0LG_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_06 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD0LA_1RE1RD_1RF0LG_1LC---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1LD0RA_1LE1LD_1LF0RG_1RC---_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_07 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RD_1LE1LF_1LA1RC_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LD_1RE1RF_1RA1LC_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LF_1LA0RA_---0RB_1RG1LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RF_1RA0LA_---0LB_1LG1RA_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1RG---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1LG---_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2922_10 : ~halts (TM_from_str "1RB0LC_1LA0LA_1LD1RF_1LE1LG_0RC1RF_1LB1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_1RD1LF_1RE1RG_0LC1LF_1RB1LE_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_11 : ~halts (TM_from_str "1RB0LC_1LA0LA_1RD0LB_0RE0LG_0RA1RF_1LD0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_1LD0RB_0LE0RG_0LA1LF_1RD0LF_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LB0LB_1RF1LC_0RG0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_1RB0RB_1LF1RC_0LG0RG_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0LE0LG_1RE0LF_0RB0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RC_0RE0RG_1LE0RF_0LB0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LA0LD_1RF0RD_1LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RA0RD_1LF0LD_1RC1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RB_1LE0LG_1LA0LD_0RA1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LB_1RE0RG_1RA0RD_0LA1LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LC_1RE1LG_1LC0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RC_1LE1RG_1RC0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2922_17 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_0RG0RE_1RF1RD_1LB1RF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB---_0LG0LE_1LF1LD_1RB1LF_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_18 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RA1RD_0LE1RF_0LA1LD_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1LA1LD_0RE1LF_0RA1RD_0LA0LG_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_19 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_0LB1RD_0RG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_0RB1LD_0LG1LE_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2922_20 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE1LA_0RA0RB_1RA0LF_1LG---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE1RA_0LA0LB_1LA0RF_1RG---_0LB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_21 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RD1LB_0RE0RA_1RA0LF_0RC---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LD1RB_0LE0LA_1LA0RF_0LC---_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_22 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA1LD_1RE1LC_1LC1RF_1RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA1RD_1LE1RC_1RC1LF_1LG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RE1RB_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LE1LB_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2922_24 : ~halts (TM_from_str "1RB0LC_1RC0RD_0RD1LD_1LE1RB_1LA0LF_0LG0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0LD1RD_1RE1LB_1RA0RF_0RG0RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
