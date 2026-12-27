(* CTL7D_2836.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2836) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0LE0LC_0RB1LG_0LA0RF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF0RD_0RE0RC_0LB1RG_0RA0LF_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB1LD_1LE1RD_1LF0LE_0LG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB1RD_1RE1LD_1RF0RE_0RG0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_02 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD0LC_1RE0LB_1RE1RF_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_0RD0RC_1LE0RB_1LE1LF_0LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_03 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA1LD_0LE0RG_1RF1LD_0LA---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LA1RD_0RE0LG_1LF1RD_0RA---_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_04 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LG1LD_1RE0LC_---0RF_1RB0RB_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RG1RD_1LE0RC_---0LF_1LB0LB_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_0LE1RF_1RA0LG_1RA1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_0RE1LF_1LA0RG_1LA1RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2836_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LE0RD_0RC0LC_1RA0LE_1RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RE0LD_0LC0RC_1LA0RE_1LG---_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_07 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RD0LC_0RE0RA_0LB0RF_1LB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LD0RC_0LE0LA_0RB0LF_1RB0RC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_0RF0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_0LF0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_09 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD0LB_1LE1LC_1LF---_1RA1RF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD0RB_1RE1RC_1RF---_1LA1LF_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_10 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0LB_1LE0RC_---0LF_1LG0LA_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LD0RB_1RE0LC_---0RF_1RG0RA_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_11 : ~halts (TM_from_str "1RB1RC_1RC---_0RD1RG_1LE1RC_1LF1LG_0RA1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD1LG_1RE1LC_1RF1RG_0LA1RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_12 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD0RA_1LB1LE_1LF0RF_---0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RD0LA_1RB1RE_1RF0LF_---0RG_0RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_13 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_14 : ~halts (TM_from_str "1RB1RD_0LB1RC_1RD---_1LE0RG_1RA0LF_1RC0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1LD---_1RE0LG_1LA0RF_1LC0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_15 : ~halts (TM_from_str "1RB1RD_0LC---_0RE0RD_1RC0LB_1LF1RA_0LG0LF_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LE0LD_1LC0RB_1RF1LA_0RG0RF_1LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2836_16 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RF_1LE---_1LB0LE_1RF0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1RD1LF_1RE---_1RB0RE_1LF0LG_0LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_17 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE---_0LA1LF_0LG0LE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD1LA_0RE---_0RA1RF_0RG0RE_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_18 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LB_0RF0RE_0RG1LC_1RE0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RB_0LF0LE_0LG1RC_1LE0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_19 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LB_1RE1LG_0RA0RC_0LC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RB_1LE1RG_0LA0LC_0RC---_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_20 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_0RF1RA_---1LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_0LF1LA_---1RG_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_21 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE0RA_1LB0LB_---1RF_0RE1RG_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LE0LA_1RB0RB_---1LF_0LE1LG_1RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_22 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RG1LC_0LA0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LE_1LG1RC_0RA0RC_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_23 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LA0RB_---1RE_1LF1RA_1LG0LF_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RA0LB_---1LE_1RF1LA_1RG0RF_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2836_24 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA0LF_1LD0RG_0RC0LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA0RF_1RD0LG_0LC0RD_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
