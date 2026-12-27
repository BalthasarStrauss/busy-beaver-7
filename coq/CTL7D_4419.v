(* CTL7D_4419.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_00 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RD_1LB0LB_1LG1LF_0LF1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LD_1RB0RB_1RG1RF_0RF1LE_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_01 : ~halts (TM_from_str "1RB---_1LC0LD_1LD0LC_1RB1LE_1RF0LE_1RA1RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD0RC_1LB1RE_1LF0RE_1LA1LG_0LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_02 : ~halts (TM_from_str "1RB---_1LC0LE_0LG1LD_1LE0LD_1LA1RF_0RF0RB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RG1RD_1RE0RD_1RA1LF_0LF0LB_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1RC0LF_0RE1RA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_1LC0RF_0LE1LA_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC1LD_1RA0LB_1RG0RC_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_1RC1RD_1LA0RB_1LG0LC_1LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_05 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LD_1LE0RB_0RF0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RD_1RE0LB_0LF0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_06 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LD_1LE0RB_1RB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RD_1RE0LB_1LB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_07 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RC_1LE0RB_0RB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LC_1RE0LB_0LB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_1LE0RC_1LB1LE_0LE1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RB_1RE0LC_1RB1RE_0RE1LG_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_09 : ~halts (TM_from_str "1RB---_1RC1LB_0LB0RD_0RD0RE_1LF0LB_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0RB0LD_0LD0LE_1RF0RB_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_10 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0LD0LE_1RD1LF_1LA0LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LG_0RD0RE_1LD1RF_1RA0RF_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4419_11 : ~halts (TM_from_str "1RB0LA_0LC1RB_0LD1LC_1RE---_0RE0RF_1LG0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LB_0RD1RC_1LE---_0LE0LF_1RG0RC_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_12 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LB0LD_1RE0LG_0RE1RC_1LA1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RB0RD_1LE0RG_0LE1LC_1RA1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_13 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RG0LD_0RE---_1LF0LC_0RE1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LG0RD_0LE---_1RF0RC_0LE1RA_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_---0LD_1RE0RB_0RE1RF_1LG1LD_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_---0RD_1LE0LB_0LE1LF_1RG1RD_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_15 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_1RE---_0RF0RE_0RF0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_1LE---_0LF0LE_0LF0LB_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4419_16 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LD_1RE1RG_1LB0RF_0RF0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RD_1LE1LG_1RB0LF_0LF0LD_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_17 : ~halts (TM_from_str "1RB0LB_0RC0RD_0RD0LB_1LE0LG_1LE0LF_0LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_0LD0RB_1RE0RG_1RE0RF_0RG1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1LA1LD_0RF1RG_---1RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_1RA1RD_0LF1LG_---1LB_0RG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LG0LD_1LA1LD_0RF1RF_1LC1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RG0RD_1RA1RD_0LF1LF_1RC1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_20 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LE_1LC1RG_1RA0LF_0LE1RF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RE_1RC1LG_1LA0RF_0RE1LF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_21 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB---_0RD0RE_1LF0LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB---_0LD0LE_1RF0RB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_22 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LG1LA_1RF1LE_1LD---_0RF0RB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RG1RA_1LF1RE_1RD---_0LF0LB_0LA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_23 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LG1LC_---1LF_1LF1LD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_0RG1RC_---1RF_1RF1RD_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4419_24 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1LA_1RE1RE_1RF1LG_1LF0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD1RA_1LE1LE_1LF1RG_1RF0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
