(* CTL7D_2869.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2869) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_00 : ~halts (TM_from_str "1RB1LD_0LC0RE_0RA1LC_1RE0LF_1RG1RA_1LC1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_0LA1RC_1LE0RF_1LG1LA_1RC1RE_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_01 : ~halts (TM_from_str "1RB1LD_0LC1RE_---1RD_1LA0LA_0RB0RF_1RG1LF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_---1LD_1RA0RA_0LB0LF_1LG1RF_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_02 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RF0RD_1LA0LF_0RC0RG_1LA1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LF0LD_1RA0RF_0LC0LG_1RA1RA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LE0LA_1RF1LG_---0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RE0RA_1LF1RG_---0LG_1RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RC_1RB0LG_0RF0RA_1LG---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD1LC_1LB0RG_0LF0LA_1RG---_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD---_0RE0RE_1RF0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_1LA0LA_0RF0RD_1RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_1RA0RA_0LF0LD_1LG0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RB_1LE1LF_1RC0LA_0LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0LB_1RE1RF_1LC0RA_0RB1RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_08 : ~halts (TM_from_str "1RB1LD_1LB1LC_0LD---_0RE0LA_1RF0RB_1RG0RF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_0RD---_0LE0RA_1LF0LB_1LG0LF_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_09 : ~halts (TM_from_str "1RB1LD_1LC0RA_---0RA_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---0LA_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_10 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LD0RC_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RD0LC_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RA1LA_1LE0RE_1LA1LF_0LC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1LA1RA_1RE0LE_1RA1RF_0RC0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2869_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG0LD_1LE---_1LF0LB_1LC0RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RG0RD_1RE---_1RF0RB_1RC0LA_1LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_14 : ~halts (TM_from_str "1RB1LD_1LC1LA_---0RA_0LE0RE_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_---0LA_0RE0LE_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_15 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_1LB1RE_1RG1RF_0RA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LA0RB_1RB1LE_1LG1LF_0LA0LD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_16 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_0RA1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_0LA1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_17 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA1LC_1LA0LF_0RF1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LA1RC_1RA0RF_0LF1LE_0RC0RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RF0LD_1RA0LA_1RC0RG_1RA1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LF0RD_1LA0RA_1LC0LG_1LA1RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_19 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RB1RD_1LA0LA_1RF0RC_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LB1LD_1RA0RA_1LF0LC_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_20 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RD_1RG0LE_0LF0LA_0RB1LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LD_1LG0RE_0RF0RA_0LB1RC_0LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_21 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RF_0LA1LE_0RC0LG_1RG1LD_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LF_0RA1RE_0LC0RG_1LG1RD_1LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2869_22 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD1RE_1LB0LA_1RG1RF_0RB---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD1LE_1RB0RA_1LG1LF_0LB---_1LC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_23 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RG_0LC0LE_0LG1RF_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LG_0RC0RE_0RG1LF_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2869_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_0LA0LE_1RA0LC_1LG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_0RA0RE_1LA0RC_1RG0LD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
