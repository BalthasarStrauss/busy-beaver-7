(* CTL7D_6182.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6182) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RD0RB_1LG1RB_1LD1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_0LD0LB_1RG1LB_1RD1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_01 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RB_0RE0LA_1LE1LA_1LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD0LB_0LE0RA_1RE1RA_1RG1RD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RB_0LE0RC_---1LA_0LF1RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LB_0RE0LC_---1RA_0RF1LA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LC_0RE0LD_1RA0RF_0RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RC_0LE0RD_1LA0LF_0LG1LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1RD_0RB0LE_1LA1LF_1RB---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1LD_0LB0RE_1RA1RF_1LB---_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RD_0LE1RB_---0LF_1RC1LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LD_0RE1LB_---0RF_1LC1RF_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RG_0LE1RB_---0LF_1RC1LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LG_0RE1LB_---0RF_1LC1RF_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_07 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE---_0RF0RE_1RA1RD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE---_0LF0LE_1LA1LD_0LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_08 : ~halts (TM_from_str "1RB0LG_1LC0LA_1LD0RC_1LE1RF_1RD---_1LA0RD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1RD0LC_1RE1LF_1LD---_1RA0LD_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1LB_1LA1RE_1RD1RF_---1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1RB_1RA1LE_1LD1LF_---1RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LE_1LF0RE_1RA---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RE_1RF0LE_1LA---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_11 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LC0RB_0RE0LB_1RF0LC_1LA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RC0LB_0LE0RB_1LF0RC_1RA---_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_12 : ~halts (TM_from_str "1RB0RA_0RC0RB_1LD0RB_0LE1RA_1LG1LF_1RD---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LB_1RD0LB_0RE1LA_1RG1RF_1LD---_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE1LE_1RA0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE1RE_1LA0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_14 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LD0LD_0RE0LA_1RF1LG_1LD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1RD0RD_0LE0RA_1LF1RG_1RD1LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LB0LD_1LE1RC_1LF---_0LG0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_0RB0RD_1RE1LC_1RF---_0RG0RE_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_16 : ~halts (TM_from_str "1RB0RB_0RC0RE_1RD0RB_0LE---_1LG1LF_0LF1RA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1LD0LB_0RE---_1RG1RF_0RF1LA_0RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_17 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1RF_1LB0LE_0RC1LE_1RA0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_0RD1LF_1RB0RE_0LC1RE_1LA0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_18 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RC_1LF0LE_---1RD_0LD0LG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD0LC_1RF0RE_---1LD_0RD0RG_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6182_19 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RF_1LE0LA_0LA1LC_0RD0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_0RD1LF_1RE0RA_0RA1RC_0LD0LG_1RE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_20 : ~halts (TM_from_str "1RB0RC_0RC1LA_0RD0RB_1RE0LE_1LF---_1LC0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RA_0LD0LB_1LE0RE_1RF---_1RC0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_21 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RE1LD_0LC0LB_1RF0RD_1LG1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_0LE1RD_0RC0RB_1LF0LD_1RG1LE_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_22 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LE0RD_0RG0RE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RE0LD_0LG0LE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_23 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LC1RA_0RE---_0RF1LA_0RB0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_0RC1LA_0LE---_0LF1RA_0LB0RG_1RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6182_24 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_1RA---_0RB1LE_1LG0RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF1RD_1LA---_0LB1RE_1RG0LD_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
