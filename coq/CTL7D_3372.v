(* CTL7D_3372.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3372) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_00 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0RE1RB_1RF1RF_1RD0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0LE1LB_1LF1LF_1LD0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_01 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_0RF0RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_0LF0LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1LC_---0RE_1RG0LF_1LE0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1RC_---0LE_1LG0RF_1RE0RE_1RA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_04 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LC_---1LE_1LA1LF_0LG0LF_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RC_---1RE_1RA1RF_0RG0RF_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_05 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LC_0RB1LE_0LF1RF_1LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RC_0LB1RE_0RF1LF_1RC0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_06 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LG_0RB0LE_1LG0RF_1RE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RG_0LB0RE_1RG0LF_1LE---_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_07 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LE_0RA1LC_0LD0RF_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RE_0LA1RC_0RD0LF_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_08 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LA_---0LE_1LB1LE_1RG0LE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RA_---0RE_1RB1RE_1LG0RE_1LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD0LC_1LE0RE_1LF1LF_1RA1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD0RC_1RE0LE_1RF1RF_1LA1RC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0LE_0RF0LC_1LB0LD_0RG1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0RE_0LF0RC_1RB0RD_0LG1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_11 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0RC_1LF0LE_1LG0LC_0LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD0LC_1RF0RE_1RG0RC_0RA0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_12 : ~halts (TM_from_str "1RB1RB_0RC0LA_1RD1LC_1RE1LF_1LC0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RA_1LD1RC_1LE1RF_1RC0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_13 : ~halts (TM_from_str "1RB1RB_1LC1RD_1LE0RB_1RC0RG_1RG0LF_---0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LD_1RE0LB_1LC0LG_1LG0RF_---0LB_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3372_14 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LG_1LA1LB_1LG0RA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RG_1RA1RB_1RG0LA_1RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_15 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LD1LA_1RE0LC_0RC0RF_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1RD1RA_1LE0RC_0LC0LF_1LE0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_16 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD0LD_1LF1RB_0RF0RB_1LG0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_17 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1LC_0LC1RG_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1RC_0RC1LG_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_18 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1RC_0LC1LC_0RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1LC_0RC1RC_0LG1LA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_19 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LA1LC_0LC0RG_0RE0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1RE_1RA1RC_0RC0LG_0LE0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_20 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0LF_0LE0LD_1RE1LC_0LA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0RF_0RE0RD_1LE1RC_0RA1RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3372_21 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA1LD_---0LE_1RA0LG_0RE0RG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RA1RD_---0RE_1LA0RG_0LE0LG_1RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_22 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB1LE_1RF0RG_0RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB1RE_1LF0LG_0LA1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_23 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RG0LD_1RE0LC_1RF0RA_1LB0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RD_1LG0RD_1LE0RC_1LF0LA_1RB0LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3372_24 : ~halts (TM_from_str "1RB1RC_0LC1RG_---1LD_1LE0LD_1LF0LB_1LA0RF_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_---1RD_1RE0RD_1RF0RB_1RA0LF_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
