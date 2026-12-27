(* CTL7D_3152.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF0LD_1LE1LC_1LA0LB_0RA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1LF0RD_1RE1RC_1RA0RB_0LA1LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_01 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_0RE1RD_1LF1RE_0LC1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LD1RC_0LE1LD_1RF1LE_0RC1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RD1LC_0RE1RD_0LF1RA_1LE---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1LD1RC_0LE1LD_0RF1LA_1RE---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LF1LD_1RE1LD_0RB1RE_---1RA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RF1RD_1LE1RD_0LB1LE_---1LA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_04 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RE_1RE1RA_1LF0RD_1RA0LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LE_1LE1LA_1RF0LD_1LA0RG_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_0RE1LA_1LF1RD_1RF1LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_0LE1RA_1RF1LD_1LF1RC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_06 : ~halts (TM_from_str "1RB0LG_0RC0LB_0RD1RF_0LE1RA_1LF1LD_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_0LD1LF_0RE1LA_1RF1RD_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3152_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0RF_1LD0LE_0LA1RF_1RA0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_0LD0LF_1RD0RE_0RA1LF_1LA0LB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RE_1LB0LA_0RF0RD_0LB1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LE_1RB0RA_0LF0LD_0RB1RC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_09 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD0RB_1LE1LF_1LC1LD_---0LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1LD0LB_1RE1RF_1RC1RD_---0RA_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_10 : ~halts (TM_from_str "1RB0LG_0RC1LG_0LD1RC_1RE1RF_1LF1LA_0RC1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_0RD1LC_1LE1LF_1RF1RA_0LC1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_11 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1RD_1LC0LE_0RF1LE_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC1LD_1RC0RE_0LF1RE_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_12 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1LF_1LE0RB_1RD1LE_1RB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1RF_1RE0LB_1LD1RE_1LB0RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_13 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1LC_0RE0RA_1RD1RF_0RA1RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD1RC_0LE0LA_1LD1LF_0LA1LE_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_14 : ~halts (TM_from_str "1RB0LG_1LC---_1LE0RD_1RC1LD_1RB1LF_1LA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RE0LD_1LC1RD_1LB1RF_1RA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_15 : ~halts (TM_from_str "1RB0LG_1LC---_1LF1LD_0RE1LA_1LC0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RF1RD_0LE1RA_1RC0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_16 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD0LD_1LE0RF_1RF0LB_0RC0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1LD0RD_1RE0LF_1LF0RB_0LC0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_17 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LF1LD_1LE0RF_1LC1RG_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RF1RD_1RE0LF_1RC1LG_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_18 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LF1LD_1LE0RF_1LF1RG_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RF1RD_1RE0LF_1RF1LG_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3152_19 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LC_0LE0RF_1LA1LB_0RC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LD0RC_0RE0LF_1RA1RB_0LC0LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_20 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE1RF_0RD1RE_0LF1LB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_1RE1LF_0LD1LE_0RF1RB_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_22 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1RC_1RE---_1RF0RE_1LA1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD1LC_1LE---_1LF0LE_1RA1LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_23 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0RB_1LE0RF_1LF1LA_1LG0LE_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---0LB_1RE0LF_1RF1RA_1RG0RE_1LB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3152_24 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RE1LA_1RF1RB_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LE1RA_1LF1LB_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
