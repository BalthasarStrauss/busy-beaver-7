(* CTL7D_5477.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5477) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_00 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_1RA1RF_0RF1LE_1RD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_1LD1RB_1LA1LF_0LF1RE_1LD0RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD---_1LA0LF_1RB1LD_0RF1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD---_1RA0RF_1LB1RD_0LF1RE_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RE_1LD1RA_0RB0RF_1LF0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LE_1RD1LA_0LB0LF_1RF0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD1LB_1LA1RD_1RG0RA_0RC1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD1RB_1RA1LD_1LG0LA_0LC1RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LC0LF_1RA0RB_0LD1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1RC0RF_1LA0LB_0RD1RC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_05 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RD0LB_1RF0LE_0RD1LE_1RA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LD0RB_1LF0RE_0LD1RE_1LA1LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_1RG1RF_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_1LG1LF_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RB_0LF0LC_0LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0LB_0RF0RC_0RG0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG1LD_1RA0RE_1LB1RF_1RE0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_0RG1RD_1LA0LE_1RB1LF_1LE0LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_09 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_1LD1RA_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_1RD1LA_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5477_10 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RB_1LE1LB_1LF0LG_---0LD_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD0LB_1RE1RB_1RF0RG_---0RD_0LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_11 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD1LC_0LE0RB_1LF1RA_1RG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0LD1RC_0RE0LB_1RF1LA_1LG0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_12 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LC_0RE1LF_1LC1LB_0RA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0RC_0LE1RF_1RC1RB_0LA1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD0RA_1LE0LG_1LB1LD_---0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1LD0LA_1RE0RG_1RB1RD_---0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RG0LD_1RE1LC_1RA1RD_0RC---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LG0RD_1LE1RC_1LA1LD_0LC---_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_15 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD1LD_1LE0LD_0RF1RG_---0RA_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD1RD_1RE0RD_0LF1LG_---0LA_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_16 : ~halts (TM_from_str "1RB1RF_1LC0LF_---0LD_1LE1LG_0RB0LC_0RG0LA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_---0RD_1RE1RG_0LB0RC_0LG0RA_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_17 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LE0LD_0LB1LD_0RA1LG_1RA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RE0RD_0RB1RD_0LA1RG_1LA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_18 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LD_0LE0LC_1RA0LB_0RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RD_0RE0RC_1LA0RB_0LG0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_19 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RF1LD_0LE0RE_0RC0LG_1RA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LF1RD_0RE0LE_0LC0RG_1LA0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_20 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA1LD_0RE0LB_---0RC_1RA1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LA1RD_0LE0RB_---0LC_1LA1LG_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_21 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB---_0LA1RE_0RA0LC_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB---_0RA1LE_0LA0RC_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_22 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0RC1LE_1LC0LG_1RC---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LB0RD_0LC1RE_1RC0RG_1LC---_0RE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5477_23 : ~halts (TM_from_str "1RB1RF_1RC0LA_0LD0RB_0LF1LE_0RA0LF_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_0RD0LB_0RF1RE_0LA0RF_1LA0RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5477_24 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RE_1RC0LF_1RC0RA_0LG0LC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LE_1LC0RF_1LC0LA_0RG0RC_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
