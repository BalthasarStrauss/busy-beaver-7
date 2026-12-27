(* CTL7D_3778.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3778) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA0LF_1RF0LA_1LE---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA0RF_1LF0RA_1RE---_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_01 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RD_0LE1LE_1RF0LD_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LD_0RE1RE_1LF0RD_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RE_1LB0LF_1LA0LA_1RG1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LE_1RB0RF_1RA0RA_1LG1LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RG_1LA1RC_0LD1LF_0LE1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LG_1RA1LC_0RD1RF_0RE1RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LC_0LE0LG_0LF0LC_1RF0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RC_0RE0RG_0RF0RC_1LF0LB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE0LE_1RB0LD_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LF_1RE0RE_1LB0RD_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RC_0LA1LA_0LB0LF_1LG1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LC_0RA1RA_0RB0RF_1RG1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RG_0RE0LD_1LD1LF_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD1LG_0LE0RD_1RD1RF_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LE0LE_1RF0LD_0RA0RD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RE0RE_1LF0RD_0LA0LD_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3778_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RF_1LB0RG_1RF0LF_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LF_1RB0LG_1LF0RF_1LA0RE_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_10 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LB_0RF0LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LE_0RA1RB_0LF0RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_11 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0LF_1RE0RA_1LC1RG_1RB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0RF_1LE0LA_1RC1LG_1LB1RF_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_12 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RF_1LA---_0RD0LA_0RC1RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LF_1RA---_0LD0RA_0LC1LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RB_1LA---_0RD1LC_1LG1LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LB_1RA---_0LD1RC_1RG1RF_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RE_0LA---_1RF0LA_1RB1RF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LE_0RA---_1LF0RA_1LB1LF_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_15 : ~halts (TM_from_str "1RB0LE_1LC---_0RF0LD_1LE0LA_0LB1LD_0RG1RF_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LF0RD_1RE0RA_0RB1RD_0LG1LF_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_16 : ~halts (TM_from_str "1RB0LE_1LC---_1LG0LD_0RE0RE_1RF0LF_1RC1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG0RD_0LE0LE_1LF0RF_1LC1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_17 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1RC_1LA0RF_1LC0LA_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1LC_1RA0LF_1RC0RA_1LB0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_18 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD0LB_1RA1RE_1RC1RG_1RF1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD0RB_1LA1LE_1LC1LG_1LF1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0RC_1RE0LG_1LA1LF_0LD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0LC_1LE0RG_1RA1RF_0RD1RF_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0LC_1LA0RB_0LB0LE_0LG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD0RC_1RA0LB_0RB0RE_0RG1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_21 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LD1LB_1RE0LG_0RA---_0RC0RG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_0RD1RB_1LE0RG_0LA---_0LC0LG_0RA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_22 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RD1RC_1LA1RF_1LC0LA_0LF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LD1LC_1RA1LF_1RC0RA_0RF0LG_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_23 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_1LE0LG_0RA1LF_1RG0LB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_1RE0RG_0LA1RF_1LG0RB_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3778_24 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1RD_---0RC_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1LD_---0LC_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
