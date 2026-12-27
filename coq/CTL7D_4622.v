(* CTL7D_4622.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4622) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_00 : ~halts (TM_from_str "1RB---_0LC0LB_0LG1LD_1LE0LA_1RF0RB_1LC0RF_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0RG1RD_1RE0RA_1LF0LB_1RC0LF_0LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LA_0RE0RG_1LF1LC_0LF1LB_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RA_0LE0LG_1RF1RC_0RF1RB_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_02 : ~halts (TM_from_str "1RB---_0LC0RD_0LB1RD_1LE0RG_1RF0LD_1RB0RF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0RB1LD_1RE0LG_1LF0RD_1LB0LF_0RB1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_03 : ~halts (TM_from_str "1RB---_0LC1RD_1RG1LA_1LE0LC_0LE1LF_1LC0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LG1RA_1RE0RC_0RE1RF_1RC0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_0RC---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_0LC---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1RD_1LG0LE_1RF1LA_0RF0RD_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF1LD_1RG0RE_1LF1RA_0LF0LD_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_06 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RD0RE_1LB0RG_0RC0LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD0RB_1LD0LE_1RB0LG_0LC0RC_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0RD_1LG1RE_0RF1RD_0LD0RA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0LD_1RG1LE_0LF1LD_0RD0LA_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_08 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_0RE1LB_1RF0LC_0RA0RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_0LE1RB_1LF0RC_0LA0LG_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_0RB1RE_1RC0RF_1LG0LD_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_0LB1LE_1LC0LF_1RG0RD_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4622_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_1LE1LD_0RF0LE_1LE1RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_1RE1RD_0LF0RE_1RE1LG_1LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_11 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LF_1RE1RC_1LF0RE_0LC1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD0RF_1LE1LC_1RF0LE_0RC1RG_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_12 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RE1RD_1LG0RC_1RF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LE1LD_1RG0LC_1LF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_13 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC0RC_1RG1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1RE1RA_0RC0LC_1LG1LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_14 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1LB0RC_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1RB0LC_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_15 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RC0LA_1RE0RF_1RD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LC0RA_1LE0LF_1LD0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_16 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LF_1LE0RC_1LF0LF_0RG1LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RF_1RE0LC_1RF0RF_0LG1RA_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_17 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RE_1LE0LG_1RF0LD_1RC0RE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0LE_1RE0RG_1LF0RD_1LC0LE_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_18 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LF_1LE0RC_1LF0LF_0RG1LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RF_1RE0LC_1RF0RF_0LG1RA_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD---_1LE0LD_0LE1LB_1RF1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD---_1RE0RD_0RE1RB_1LF1LG_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4622_20 : ~halts (TM_from_str "1RB0LC_1LB1RC_1LE0RD_1RC0RA_0LA1LF_1LC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1RE0LD_1LC0LA_0RA1RF_1RC1RG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_21 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_0RC---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_0RE1RF_0LC---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LC_1RE0LD_1RE0RF_0LG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RC_1LE0RD_1LE0LF_0RG1LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_23 : ~halts (TM_from_str "1RB0LD_0LC0RG_---1RD_1LE0LF_1LA1RF_0LB0RD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_---1LD_1RE0RF_1RA1LF_0RB0LD_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4622_24 : ~halts (TM_from_str "1RB0LD_0LC1RD_---1RD_0RE0LG_0RF1LE_1LF1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_---1LD_0LE0RG_0LF1RE_1RF1RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
