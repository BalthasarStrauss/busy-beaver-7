(* CTL7D_3414.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3414) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_00 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LD_1RE0RF_1LB1RF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RD_1LE0LF_1RB1LF_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_01 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_0RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_02 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0RD_0LA1RE_1RF0RG_1RD1LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0LD_0RA1LE_1LF0LG_1LD1RF_0RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_03 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_04 : ~halts (TM_from_str "1RB1LG_1LC1LC_1LF0LD_1RE0RF_1RC0LA_1RD0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_1RF0RD_1LE0LF_1LC0RA_1LD0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_05 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RD1LC_1RE0RB_0LF1LE_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LD1RC_1LE0LB_0RF1RE_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3414_06 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RF1LD_0LE0RF_0RB---_1LD0RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LF1RD_0RE0LF_0LB---_1RD0LA_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_07 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD1LC_1RE0LA_0RF0RG_---1RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD1RC_1LE0RA_0LF0LG_---1LA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_08 : ~halts (TM_from_str "1RB1LG_1RC0LB_0LD1RA_---1LE_1RG0LF_1RG1LD_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0RD1LA_---1RE_1LG0RF_1LG1RD_0RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_09 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1RF_1LB0RE_0RA1LC_---1RE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1LF_1RB0LE_0LA1RC_---1LE_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_10 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RE_0RE---_1RF1RA_1LA1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LE_0LE---_1LF1LA_1RA1RF_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_11 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD1RD_1LE0RE_0LB0LA_---1LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD1LD_1RE0LE_0RB0RA_---1RG_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_12 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0RE_1LB1RA_1LD0LA_---0RD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0LE_1RB1LA_1RD0RA_---0LD_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_13 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0LB_0RE1RF_1LF0LA_0LE0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1LD0RB_0LE1LF_1RF0RA_0RE0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_14 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_1RF0LC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LE_1LF0RC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3414_15 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0RA_1LB1RE_1LF1LA_---1LE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD0LA_1RB1LE_1RF1RA_---1RE_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_16 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD1RF_---1LE_1LA0LB_1RB1LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD1LF_---1RE_1RA0RB_1LB1RG_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_17 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0LB_1LE1RC_1LA0LE_0RB---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0RB_1RE1LC_1RA0RE_0LB---_0RE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_18 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD---_1RE0LE_0RF0LB_0RG1RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD---_1LE0RE_0LF0RB_0LG1LA_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_19 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD0LD_0RE1RG_0LF1LF_1LC1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD0RD_0LE1LG_0RF1RF_1RC1RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3414_20 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1LE_1LC1RD_1LF0RA_1LG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1RE_1RC1LD_1RF0LA_1RG1RB_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LC1RD_1RG0LE_1RF1LE_0RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RC1LD_1LG0RE_1LF1RE_0LG0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_22 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD0RA_1LE---_1LG0LF_0LG1LB_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD0LA_1RE---_1RG0RF_0RG1RB_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_23 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1LG_0LE0RG_1RF0LC_1LA---_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1RG_0RE0LG_1LF0RC_1RA---_0RD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3414_24 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1LG_0LE0RG_1RF0LC_1RA---_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1RG_0RE0LG_1LF0RC_1LA---_0RD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
