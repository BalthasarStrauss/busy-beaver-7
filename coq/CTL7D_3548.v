(* CTL7D_3548.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3548) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_00 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RG_0RE1LE_0LC1LF_1LG0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LG_0LE1RE_0RC1RF_1RG0RC_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_01 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0LB_1RE1RG_1RF0LB_1LA1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0RB_1LE1LG_1LF0RB_1RA1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LD_1RE0LD_1RF0RD_1LB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RD_1LE0RD_1LF0LD_1RB0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA0RB_1RB0LB_0RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA0LB_1LB0RB_0LG1LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_04 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RB_1LE0LC_0RA0LD_1RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LB_1RE0RC_0LA0RD_1LE0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3548_05 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD0LC_1LE0RE_1RA1LC_---1RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD0RC_1RE0LE_1LA1RC_---1LG_0LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_06 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0RA_1LE1LD_1RC1LF_---0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0LA_1RE1RD_1LC1RF_---0RG_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1LD1RF_1RF1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1RD1LF_1LF1LG_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LC_1RE0LE_1RF1LG_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RC_1LE0RE_1LF1RG_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_10 : ~halts (TM_from_str "1RB1LC_0LA1RC_1LD0LC_1LE0LF_1RD---_0RB1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_1RD0RC_1RE0RF_1LD---_0LB1LG_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RG_---1RC_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LG_---1LC_0RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_1RG1LE_0RB1RE_1RC1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_1LG1RE_0LB1LE_1LC1RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_13 : ~halts (TM_from_str "1RB1LC_0LB1LC_0LD0RD_1RE0LE_1RF1LG_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1RC_0RD0LD_1LE0RE_1LF1RG_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_14 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LE1LA_---0LE_1LF1LB_0RG1RF_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_1RE1RA_---0RE_1RF1RB_0LG1LF_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3548_15 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1RC_0LD1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1LC_0RD1LF_0LG0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_16 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LD0LB_1RE0RA_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_1RD0RB_1LE0LA_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_17 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1LE1LA_1LF1RA_1RG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RA_1RE1RA_1RF1LA_1LG1LB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3548_18 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LF_1LA0LG_1RB0LA_1LG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RF_1RA0RG_1LB0RA_1RG---_1RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_19 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RG_0LE1LA_---1LF_0LA0LD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LG_0RE1RA_---1RF_0RA0RD_1LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_20 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LA_0RG1RE_0LE1RF_1LA1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RA0RA_0LG1LE_0RE1LF_1RA1LD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_21 : ~halts (TM_from_str "1RB1LC_0RC1RC_0RD0LA_1LD0RE_0LF1LE_1LA1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_0LD0RA_1RD0LE_0RF1RE_1RA1RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_22 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_1RE0LG_---0RF_0RG1LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_1LE0RG_---0LF_0LG1RA_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_23 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD---_1LA1LE_1LF1RF_0LD0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD---_1RA1RE_1RF1LF_0RD0LG_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3548_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_0RE0LD_1LA1RE_0LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1RF_0LE0RD_1RA1LE_0RA0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
