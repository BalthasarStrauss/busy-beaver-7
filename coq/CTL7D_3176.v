(* CTL7D_3176.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3176) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_00 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1LE1LD_0RA1RG_0RE1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_1RE1RD_0LA1LG_0LE1LF_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_01 : ~halts (TM_from_str "1RB1RF_1LC---_1LG0LD_0RE1RG_1RA0LG_1LF0RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RG0RD_0LE1LG_1LA0RG_1RF0LC_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LD0LB_1RE0LC_1RG0RA_0RE---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RD0RB_1LE0RC_1LG0LA_0LE---_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RG1RD_---1RE_0RF1RC_1LF0LB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LG1LD_---1LE_0LF1LC_1RF0RB_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_04 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0LD_0LE0LD_1LC1LB_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0RD_0RE0RD_1RC1RB_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_05 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD0LB_1LE0LG_0RA1RE_0RE0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD0RB_1RE0RG_0LA1LE_0LE0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_06 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3176_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG0LD_1RE0LB_1RA---_1RD0RC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG0RD_1LE0RB_1LA---_1LD0LC_0LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LB_0LG0RE_1RA0RC_0RC---_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LD0RB_0RG0LE_1LA0LC_0LC---_0RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE1LD_1LB0LA_0RA1LG_0LF1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE1RD_1RB0RA_0LA1RG_0RF1LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA1LD_1LE0LA_0LF0LC_0RC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LA1RD_1RE0RA_0RF0RC_0LC1RG_---0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1RE0LB_0RA1RG_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1LE0RB_0LA1LG_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1RE0LD_0RA---_0RG0LC_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0LB_1LE0RD_0LA---_0LG0RC_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RB0LD_0LE0LC_1RE0RA_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LB0RD_0RE0RC_1LE0LA_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE1LD_1LE0LC_1RB0LC_0RB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE1RD_1RE0RC_1LB0RC_0LB1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG1RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_16 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LF1LD_1LA1LE_---0LC_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RF1RD_1RA1RE_---0RC_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_17 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_1LF0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_1RF0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0LA_0RB0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0RA_0LB0LG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1LE1LG_1RA1LA_0LD0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RC_1RE1RG_1LA1RA_0RD0LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_20 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LE0LD_0LC1LC_1RA0LB_1RE0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RE0RD_0RC1RC_1LA0RB_1LE0RF_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_21 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LD_0LE0LG_1LF0LC_0RA0LC_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD0RD_0RE0RG_1RF0RC_0LA0RC_1LF1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3176_22 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LA_1LE0RF_---1LB_0RG1RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1LD0RA_1RE0LF_---1RB_0LG1LF_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_23 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD0RB_1LE0RA_1LA0LD_---0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0LD0LB_1RE0LA_1RA0RD_---0RE_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3176_24 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LG_0RA0LE_0LG1LC_0LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RG_0LA0RE_0RG1RC_0RG1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
