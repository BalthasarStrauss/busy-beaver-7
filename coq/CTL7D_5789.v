(* CTL7D_5789.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5789) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RC_1RD0LE_0LF1LF_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LC_1LD0RE_0RF1RF_0LB0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1RB_1LE0RC_1LF0RF_0LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1LB_1RE0LC_1RF0LF_0RA1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LE_1LE0RD_0LF1LA_1RB0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RE_1RE0LD_0RF1RA_1LB0LG_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LC_1LE0LF_0RB1LA_1LG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RC_1RE0RF_0LB1RA_1RG1LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE1LG_1LF1LA_0RB0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RE_1RE1RG_1RF1RA_0LB0LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LF_1LE---_0LA1RA_0RE1LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RF_1RE---_0RA1LA_0LE1RG_0RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_06 : ~halts (TM_from_str "1RB0LC_1LA0RA_0RD1LA_1RE---_1LG1LF_1LC1RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_0LD1RA_1LE---_1RG1RF_1RC1LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1LE_1RE1RG_1RA0LF_1LB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD1RE_1LE1LG_1LA0RF_1RB1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RC1LD_1RB0LF_1RD1RA_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LC1RD_1LB0RF_1LD1LA_0RE1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_10 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD1LG_1LA1RF_1LF0RF_1RB1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD1RG_1RA1LF_1RF0LF_1LB1LD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5789_11 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RF_0LB1LF_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE0LF_0RB1RF_1LG---_0LD0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_12 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RE_0RE0LF_0RC1RC_0LD1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1LE_0LE0RF_0LC1LC_0RD1LA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LE_0RC1LF_1LF0LA_---1LG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD1RE_0LC1RF_1RF0RA_---1RG_1LB0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_14 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RF0LD_0RE1LF_0RB1LA_0LG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LF0RD_0LE1RF_0LB1RA_0RG0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_15 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RC1LA_1RF0RE_1RF1RG_1RA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LC1RA_1LF0LE_1LF1LG_1LA0RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5789_16 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RG0LD_1LE0RA_1LF1RA_1LA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LG0RD_1RE0LA_1RF1LA_1RA1RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_17 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RD0LC_0RE1RA_0LG1RF_0RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LD0RC_0LE1LA_0RG1LF_0LG---_1RA0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_18 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RG1LD_0LE0RC_0RA0LA_1RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LG1RD_0RE0LC_0LA0RA_1LA1LE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_19 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LC_0RE1LA_---0RD_1LC1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RC_0LE1RA_---0LD_1RC1LG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_20 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LG_0LF---_0LA1LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1RC_1RE1RG_0RF---_0RA1RD_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_21 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_0LB0LE_---0LF_1LG0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_0RB0RE_---0RF_1RG0LC_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_22 : ~halts (TM_from_str "1RB0LD_0LC---_0LC1LD_1LE1RG_1RF0LC_0RF1RD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RC1RD_1RE1LG_1LF0RC_0LF1LD_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_23 : ~halts (TM_from_str "1RB0LD_0LC1RA_---1LA_0RF1LE_1LF1LD_0LA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_---1RA_0LF1RE_1RF1RD_0RA1LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5789_24 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_1LE0LF_0LF0RA_0RB1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_1RE0RF_0RF0LA_0LB1RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
