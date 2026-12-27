(* CTL7D_6073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6073) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_00 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LA_0LD1RA_0RF---_1LF0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RA_0RD1LA_0LF---_1RF0LG_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_01 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_1LE1LD_0RA0LC_1RG0RE_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_1RE1RD_0LA0RC_1LG0LE_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_02 : ~halts (TM_from_str "1RB0RF_1LC0LA_---0LD_0RE0LG_0LF0RA_1RA0LB_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---0RD_0LE0RG_0RF0LA_1LA0RB_1RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RE0LD_0RB0LB_0RD1RA_1RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LE0RD_0LB0RB_0LD1LA_1LG1LD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_04 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LG0LD_0RE1LD_1RA1RB_0LE---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RG0RD_0LE1RD_1LA1LB_0RE---_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1LE0LE_1RA0LG_0RA---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD0RC_1RE0RE_1LA0RG_0LA---_1LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_06 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RD0LB_1LG0RE_1RB1RD_---0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LD0RB_1RG0LE_1LB1LD_---0RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0RE0LF_---0RF_1RA0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0LE0RF_---0LF_1LA0RG_0RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0LB1LG_1RB---_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0RB1RG_1LB---_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_09 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1LE_1LB1LA_0RA1LC_---1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD1RE_1RB1RA_0LA1RC_---1LG_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_10 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_0RE0RF_1LB---_1LF0RA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_0LE0LF_1RB---_1RF0LA_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6073_11 : ~halts (TM_from_str "1RB0RG_0LC0LA_0RA1LD_1RE0LF_1LD1RD_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_0LA1RD_1LE0RF_1RD1LD_1LA0RF_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LE1LD_1LC0LA_0RB---_1RA1RD_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RE1RD_1RC0RA_0LB---_1LA1LD_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_13 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD1RC_1LE0LF_---1LF_1LB1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD1LC_1RE0RF_---1RF_1RB1RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_14 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE1RD_0LD1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE1LD_0RD1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_15 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0RA_1LE1LA_1RG0LF_0LD0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0LA_1RE1RA_1LG0RF_0RD0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_16 : ~halts (TM_from_str "1RB0RG_0RC1RD_1RD1RA_1LE0RD_1LF0LE_0LC1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1LD1LA_1RE0LD_1RF0RE_0RC1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_1LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_18 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RD1LD_0LE0LD_0RF1RA_0RA---_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LD1RD_0RE0RD_0LF1LA_0LA---_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_19 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RA1LD_0RE0LF_1RA1RE_1LD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LA1RD_0LE0RF_1LA1LE_1RD0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_20 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RD0LB_0RA1RE_1RD0RD_0LB0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0LD0RB_0LA1LE_1LD0LD_0RB0RC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_0RD---_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RF_0LD---_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE0LF_1LF0LC_1LG1LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LE0RF_1RF0RC_1RG1RE_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_0RA1LE_1LG0LC_0LE---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_0LA1RE_1RG0RC_0RE---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6073_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB1LD_0LE0LA_1RF0LC_0LB---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB1RD_0RE0RA_1LF0RC_0RB---_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
