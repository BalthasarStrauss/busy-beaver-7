(* CTL7D_2778.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2778) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LC_1RE0RE_1RF1RE_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1RC_1LE0LE_1LF1LE_1LA0RC_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_01 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RG_1LE1RA_0LF0RE_1LA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD1LG_1RE1LA_0RF0LE_1RA0LD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_02 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LG_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_03 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_04 : ~halts (TM_from_str "1RB0LE_0LC---_0RD1LC_1LC1LE_1RF0LF_0RG1LA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_0LD1RC_1RC1RE_1LF0RF_0LG1RA_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_05 : ~halts (TM_from_str "1RB0LE_0LC0LB_1RC0RD_1RE1RD_1LF0LG_---1LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_1LC0LD_1LE1LD_1RF0RG_---1RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_06 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LA_1LE1LA_1LF0LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1RA_1RE1RA_1RF0RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_1RD1LE_1LF1LC_1RG0LA_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_1LD1RE_1RF1RC_1LG0RA_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD---_1LE0RG_0LF1LD_0LA0RD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD---_1RE0LG_0RF1RD_0RA0LD_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_09 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD1RA_1LE1RA_---1LF_0LG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD1LA_1RE1LA_---1RF_0RG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_10 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0LA_1LA1RE_1RC1LF_---1LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0RA_1RA1LE_1LC1RF_---1RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC0LF_1RE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC0RF_1LE1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD0RA_1RE---_1LF1LG_0LA1LE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0RD0LA_1LE---_1RF1RG_0RA1RE_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LE0RB_0LF1LD_0LA0RG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RE0LB_0RF1RD_0RA0LG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LC_1LE0RG_0LF1LD_1RC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RC_1RE0LG_0RF1RD_1LC0RE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2778_15 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA1RD_0LF0LC_1LA0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA1LD_0RF0RC_1RA0LB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_16 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RE_1RE1LD_1RG1LF_---0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LE_1LE1RD_1LG1RF_---0RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_17 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0RG_1LF0LA_1LD---_0LG0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0LG_1RF0RA_1RD---_0RG0RC_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_18 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1LE_1LA1RE_0RD1LG_1RE1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1RE_1RA1LE_0LD1RG_1LE1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_19 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LB---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RB---_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_20 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LB0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RB0RE_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_21 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RA_1LE0RF_---1LF_0LG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LA_1RE0LF_---1RF_0RG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2778_22 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LE1RF_1LA0LE_0RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LA_1RE1LF_1RA0RE_0LE1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_23 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RB_0RE0RA_1LF0LG_0LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LB_0LE0LA_1RF0RG_0RA0RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2778_24 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LA_1LE1LF_1LA0LC_0LG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RA_1RE1RF_1RA0RC_0RG1LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
