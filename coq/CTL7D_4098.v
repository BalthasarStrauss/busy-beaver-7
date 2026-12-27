(* CTL7D_4098.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4098) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4098_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LA1LD_1RC1RB_1RG1RF_1LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RA1RD_1LC1LB_1LG1LF_1RA0LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA0LD_1LC0RE_1RF0RG_0RD1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_1RA0RD_1RC0LE_1LF0LG_0LD1LC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_02 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LD1LA_1RE0LC_0RD1RF_0RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RD1RA_1LE0RC_0LD1LF_0LG---_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_03 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1RC_1RG1RE_1LF0RA_0LG0LF_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0RD1LC_1LG1LE_1RF0LA_0RG0RF_1LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_04 : ~halts (TM_from_str "1RB1LC_1RC0LC_1RD0LB_1RE0RF_1LA0RC_1RG1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1LD0RB_1LE0LF_1RA0LC_1LG1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_05 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD1RE_0LE---_1LA0RF_1LG1RC_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD1LE_0RE---_1RA0LF_1RG1LC_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_06 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LF_1LE0RA_1RF0LC_---1RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RF_1RE0LA_1LF0RC_---1LG_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_07 : ~halts (TM_from_str "1RB1LD_0LC---_1LE0LD_1RE0LG_0RF0RC_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RE0RD_1LE0RG_0LF0LC_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_08 : ~halts (TM_from_str "1RB1LD_0LC---_1LF0LD_0LE1LC_1RA0RG_1RG0LC_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RF0RD_0RE1RC_1LA0LG_1LG0RC_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_09 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LG0RD_0RE---_1RF0LC_0RB0RA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1RG0LD_0LE---_1LF0RC_0LB0LA_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_10 : ~halts (TM_from_str "1RB1LD_0LC0RG_---1LD_0LE1LF_0RF0LE_0LG0LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_---1RD_0RE1RF_0LF0RE_0RG0RC_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_11 : ~halts (TM_from_str "1RB1LD_0LC1RF_---0LD_0LE1LE_1RF1LA_1LD1RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_---0RD_0RE1RE_1LF1RA_1RD1LG_0LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LA_0LA0LD_1RG0RE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RA_0RA0RD_1LG0LE_1LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4098_13 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_1LB1LG_1RG0RF_1RC1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1RD1LE_1RB1RG_1LG0LF_1LC1LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_1LB0LG_1LG0RF_1RD0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RC_1RD1LE_1RB0RG_1RG0LF_1LD0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_15 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0LC_0LE0RF_1LC1LE_---1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0RC_0RE0LF_1RC1RE_---1LG_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_16 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RD_1LE0LA_0RE1LF_1LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0LD_1RE0RA_0LE1RF_1RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_17 : ~halts (TM_from_str "1RB1LD_0RC1LC_1RD0LA_1RE1LA_1LA0RF_0RC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RC_1LD0RA_1LE1RA_1RA0LF_0LC1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_18 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LF1RD_1RE1RB_0LA---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RF1LD_1LE1LB_0RA---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_19 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RD0LB_0RG1RE_1LF0LC_---0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LD0RB_0LG1LE_1RF0RC_---0RG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_20 : ~halts (TM_from_str "1RB1LD_1LC0LG_---1RA_0RC1RE_0LF1RF_1LB1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---1LA_0LC1LE_0RF1LF_1RB1LD_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_21 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_0LE1LA_1RA0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_0RE1RA_1LA0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_22 : ~halts (TM_from_str "1RB1LD_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_23 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1RD_1RE0LA_1RC0LF_0LG1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LA1LD_1LE0RA_1LC0RF_0RG1RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4098_24 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_1LB1RE_1RG1RF_0RA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LA0RB_1RB1LE_1LG1LF_0LA0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
