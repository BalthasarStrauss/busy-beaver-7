(* CTL7D_6613.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6613) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_00 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RF1LD_1LA0RE_---1RA_1LA0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LF1RD_1RA0LE_---1LA_1RA0LG_1LF1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_01 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LC_1RF0RE_1RD---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RC_1LF0LE_1LD---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE0RE_1RA0RA_1LG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE0LE_1LA0LA_1RG1LA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_03 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE1LE_1RA0RA_1LG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE1RE_1LA0LA_1RG0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_04 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RD_0LE0RC_1RA0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LD_0RE0LC_1LA0RD_1LG---_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_06 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LC0RB_1RB0LE_0LF1RE_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1RC0LB_1LB0RE_0RF1LE_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6613_07 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RA1LB_1RE0RC_0LF1LB_---1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_0LA1RB_1LE0LC_0RF1RB_---1LG_1RF1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD1RD_0LE0RC_1RF0LD_0LF1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD1LD_0RE0LC_1LF0RD_0RF1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RE_1LC0LG_1RC0RF_0RC---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB1LE_1RC0RG_1LC0LF_0LC---_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_10 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD1LE_1LB0LC_0RA1RF_1RG0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD1RE_1RB0RC_0LA1LF_1LG0LE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6613_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RG_1LA1LD_0RF1RB_1LD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA1LG_1RA1RD_0LF1LB_1RD0RD_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_1LE1LD_0RF1LA_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LG_1RE1RD_0LF1RA_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LA0LA_1RB1RF_0RE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0RE_1RA0RA_1LB1LF_0LE1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6613_14 : ~halts (TM_from_str "1RB0LD_1RC1LC_0LD0RF_1LB1LE_0LG0LA_1RD0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_0RD0LF_1RB1RE_0RG0RA_1LD0LB_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_15 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0RG_1LE1LD_0RB1LA_1RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_0RA0LG_1RE1RD_0LB1RA_1LG1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6613_16 : ~halts (TM_from_str "1RB0LE_0LC1LE_0LD1LC_0RA0RG_0RF1RE_1RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0RD1RC_0LA0LG_0LF1LE_1LD1LA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_17 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LG0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_18 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RG0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LG0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_19 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LG0LD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_20 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA0RB_0LF1RE_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RC0LB_0RA0LB_0RF1LE_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_21 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA1LA_1RE1RD_1LC0LF_1LG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RA1RA_1LE1LD_1RC0RF_1RG1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_22 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LD0LC_1LE0LG_0RF1RA_1RF0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RD0RC_1RE0RG_0LF1LA_1LF0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_1LF1RE_0LA0RD_0LA---_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LA_1RF1LE_0RA0LD_0RA---_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6613_24 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1LG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1RG_0LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
