(* CTL7D_3759.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3759) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_00 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD1RG_1RE0LF_1RF0RF_1LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD1LG_1LE0RF_1LF0LF_1RD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_01 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_---1LE_1LA0LB_0LD0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_---1RE_1RA0RB_0RD0LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_02 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LG_1LE1RD_0LC1LA_---0LE_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RG_1RE1LD_0RC1RA_---0RE_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_03 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RF1LD_0LE0LC_1LC0LA_1LC1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1LF1RD_0RE0RC_1RC0RA_1RC1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_04 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1LE0LA_1LF1LE_1LG1LB_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1RE0RA_1RF1RE_1RG1RB_1LG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RA_0LE---_1LF1LC_0LA1RA_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LA_0RE---_1RF1RC_0RA1LA_0RE1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF1LD_0LG0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF1RD_0RG0LA_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_07 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0RA_1RE1RD_1RF1LB_0RG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0LA_1LE1LD_1LF1RB_0LG---_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0LA_---0LF_1RC0LA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0RA_---0RF_1LC0RA_0RE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_09 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LD_1RE0LG_1LF0LA_0LC0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RD_1LE0RG_1RF0RA_0RC0LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3759_10 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD1RA_1LE0RF_0LA0LD_0LE---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD1LA_1RE0LF_0RA0RD_0RE---_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_11 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD---_1LD0LE_1RA0LA_1RA0LE_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD---_1RD0RE_1LA0RA_1LA0RE_0LE0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_12 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD---_1RE1LD_1LF1RG_---0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD---_1LE1RD_1RF1LG_---0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_13 : ~halts (TM_from_str "1RB1LG_1LC---_---0LD_1RE0LE_1RF1LC_1LA0LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_---0RD_1LE0RE_1LF1RC_1RA0RG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_14 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0LC_0RE---_0LC1RF_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0RC_0LE---_0RC1LF_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_15 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_0RB1LC_0LD0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_0LB1RC_0RD0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_16 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1LD_0RE0LE_0LB1LF_1LG0LA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_---1RD_0LE0RE_0RB1RF_1RG0RA_1LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_17 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF1LA_0RC1RE_1LD0LC_0LA---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RF1RA_0LC1LE_1RD0RC_0RA---_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_18 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_0LE1LB_1LA1RF_0RG0LB_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_0RE1RB_1RA1LF_0LG0RB_0RA1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE1LD_1LE1RD_1LA0LE_0LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE1RD_1RE1LD_1RA0RE_0RC1LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_20 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_21 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LA0LD_1LB1RA_0LB0RF_1LB1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RA0RD_1RB1LA_0RB0LF_1RB1LD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_22 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LA_0RA1RE_1LD1LF_0LC0LE_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_---1RA_0LA1LE_1RD1RF_0RC0RE_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_23 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3759_24 : ~halts (TM_from_str "1RB1LG_1RC0LB_0RD0LF_0RE1RB_1RF1LC_1LC1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0LD0RF_0LE1LB_1LF1RC_1RC1RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
