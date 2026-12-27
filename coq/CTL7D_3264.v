(* CTL7D_3264.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3264) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LC0LD_---1RE_1LA1RG_1RG0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RC0RD_---1LE_1RA1LG_1LG0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3264_01 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RG_1RA0LE_0LD1LD_---0RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LG_1LA0RE_0RD1RD_---0LA_0LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1RD_1LB1RG_1RE0RA_0LB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD1LD_1RB1LG_1LE0LA_0RB0LF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_03 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RG_0LD0RE_1LF1LA_1LA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LG_0RD0LE_1RF1RA_1RA0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3264_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1LE_1LE0RE_1RB1LF_0LG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1RE_1RE0LE_1LB1RF_0RG1RA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD0LG_1LE0RA_---0LA_0RC0LC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD0RG_1RE0LA_---0RA_0LC0RC_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RA_1LA0LD_1RD---_0LG0LA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LA_1RA0RD_1LD---_0RG0RA_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_07 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RG_0RA1LE_0RA0LB_0LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LG_0LA1RE_0LA0RB_0RD---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3264_08 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LD1RD_0RE---_1RF0LA_1LA0RC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1RD1LD_0LE---_1LF0RA_1RA0LC_1RB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_09 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LF1LD_0LE1LE_1LA1LC_---0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RF1RD_0RE1RE_1RA1RC_---0RG_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_10 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_0RG0LD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_0LG0RD_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_11 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RF1LD_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1LF1RD_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0RA_1LE1RC_1LF0RA_1LA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_0LD0LA_1RE1LC_1RF0LA_1RA0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_13 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD0LD_0RE0RF_1LF1RA_0LB---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD0RD_0LE0LF_1RF1LA_0RB---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_14 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD1LF_0RE0RF_1LF1RA_0LB---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD1RF_0LE0LF_1RF1LA_0RB---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3264_15 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0LE_1RE0RA_1LC1RF_1LC0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0RE_1LE0LA_1RC1LF_1RC0RA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3264_16 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0LE_1RE0RA_1LC1RF_1LC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0RE_1LE0LA_1RC1LF_1RC0RA_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_17 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1RA_1LE---_1RA1LF_1RA0LE_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1LA_1RE---_1LA1RF_1LA0RE_0RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_18 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD1LF_1LE0LA_1LA0LC_0RB0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_0LD1RF_1RE0RA_1RA0RC_0LB0RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_19 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0RF_0LE---_1LA1LF_1LC0LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0RD0LF_0RE---_1RA1RF_1RC0RE_0RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_20 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RA_0LE---_1LF1LC_0LA1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LA_0RE---_1RF1RC_0RA1RA_0LC1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_21 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RA_0LE0LD_1LF1LE_---0LA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1LA_0RE0RD_1RF1RE_---0RA_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_22 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD0RD_0RE0RG_0LA1LF_1LG---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD0LD_0LE0LG_0RA1RF_1RG---_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_23 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1LA_1LE0RC_---1LF_1LA1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD1RA_1RE0LC_---1RF_1RA1RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3264_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RF1LD_1LE---_0LB0LC_1LF0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LF1RD_1RE---_0RB0RC_1RF0LA_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
