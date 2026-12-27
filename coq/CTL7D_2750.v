(* CTL7D_2750.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2750) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_00 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD1LD_1RE1LC_0RF0RC_0RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD1RD_1LE1RC_0LF0LC_0LG1LA_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_01 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0LB_0RA1LE_0LG1LF_1RA1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0RB_0LA1RE_0RG1RF_1LA1RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RG_1LB0LF_1LD0LD_1LA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LG_1RB0RF_1RD0RD_1RA1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_03 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RC_0RB1LA_---0LC_1RA1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LC_0LB1RA_---0RC_1LA1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_04 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RF_1LA1RD_---1LD_1RA0LG_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0LF_1RA1LD_---1RD_1LA0RG_1LG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_05 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1RG_0LA---_1LF1RC_1LB0LB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD1LG_0RA---_1RF1LC_1RB0RB_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_06 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD0RF_1LA0LE_1LD1LE_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1LD0LF_1RA0RE_1RD1RE_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_07 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1LG_1RA1LE_0RF0LC_---1RD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1RG_1LA1RE_0LF0RC_---1LD_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LG_1LA1LE_0LF1LC_1LD1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RG_1RA1RE_0RF1RC_1RD1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2750_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RA_1RF0LE_1LD0LE_1RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LA_1LF0RE_1RD0RE_1LA0LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_10 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_1LE1LA_0RG0LF_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1LD1LA_1RE1RA_0LG0RF_1RD1RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_11 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD0LG_1LE---_0LF1LE_1RG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD0RG_1RE---_0RF1RE_1LG0RC_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_12 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RF0LC_1RB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LF0RC_1LB0RG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2750_13 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0RA_1RG0LE_1RD1LF_0LE0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0LA_1LG0RE_1LD1RF_0RE0RB_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_14 : ~halts (TM_from_str "1RB0RF_0LC1LA_1RD1LC_1RE0LD_1RA1RG_1RC1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_1LD1RC_1LE0RD_1LA1LG_1LC1RE_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_15 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RG1RD_1LE---_1LF0LF_1RA0LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LG1LD_1RE---_1RF0RF_1LA0RE_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_16 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_1LG0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2750_17 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC1RD_1RA1LE_1LB0LE_1RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC1LD_1LA1RE_1RB0RE_1LA1LG_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_18 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD---_1LE0RD_1LF0LD_1RA0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_0RD---_1RE0LD_1RF0RD_1LA0RE_1LD1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_19 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LE1LD_0LB0LD_0RA---_1RG0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1RE1RD_0RB0RD_0LA---_1LG0LG_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_20 : ~halts (TM_from_str "1RB0RF_1LC0LC_0RE1LD_1LB0RC_1RG1RF_0RD1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0LE1RD_1RB0LC_1LG1LF_0LD1LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_21 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD0LB_1RG1RE_1LA0RF_1LB1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD0RB_1LG1LE_1RA0LF_1RB1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2750_22 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA1LD_0RE1LB_---0RD_1LA1RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA1RD_0LE1RB_---0LD_1RA1LA_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_23 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE1LD_1LB0LB_---0RA_0RB1RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE1RD_1RB0RB_---0LA_0LB1LE_1RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2750_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0LE0LG_1RE1LB_1LA---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0RE0RG_1LE1RB_1RA---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
