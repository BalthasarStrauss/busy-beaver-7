(* CTL7D_4626.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4626) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LG0LD_0LE1LC_1RF1LG_1LD---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RG0RD_0RE1RC_1LF1RG_1RD---_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_02 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LD_0LE1LD_1RF1LE_0RA1RC_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RD_0RE1RD_1LF1RE_0LA1LC_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA1RG_0RA0LF_0RC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA1LG_0LA0RF_0LC1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_04 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RE_0LE---_1LF0RA_0LF1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LE_0RE---_1RF0LA_0RF1RG_1LC0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_05 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RE_1LC---_1RG0LF_0LA1LF_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LE_1RC---_1LG0RF_0RA1RF_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_06 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LE1LG_---1RF_0LA0LD_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RE1RG_---1LF_0RA0RD_1RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RD1RC_1LE1RA_0RD0LE_---0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1LD1LC_1RE1LA_0LD0RE_---0RG_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RG_0LA---_1RF1LE_0LA0RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LG_0RA---_1LF1RE_0RA0LG_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4626_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_1LE---_1RB1LF_1LE0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RF_1RE---_1LB1RF_1RE0RE_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LE0RD_1LA1RD_1RF1RE_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RE0LD_1RA1LD_1LF1LE_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_11 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD1LE_1LC---_1LG1LA_0RB0RG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1LD1RE_1RC---_1RG1RA_0LB0LG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_1RE0LG_0RB0LB_---0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RF_1LE0RG_0LB0RB_---0RA_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_0RG0LB_0RF1RA_0RD1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_0LG0RB_0LF1LA_0LD1LB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LE_---1LE_1LG1LA_1LE1RF_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RE_---1RE_1RG1RA_1RE1LF_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_15 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RF---_0LG0LA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LF---_0RG0RA_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_16 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_1LF0LB_0LA0RC_0RB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_1RF0RB_0RA0LC_0LB1RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_17 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1LC_0LE0LD_1RE0RF_1LG0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1RC_0RE0RD_1LE0LF_1RG0LG_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_18 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LC_1RB0LE_0LF0LC_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RC_1LB0RE_0RF0RC_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0RF_0RE0LA_1LA1RE_0LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0LF_0LE0RA_1RA1LE_0RE1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0RA_1RA0RF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_1RG0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_1LG0RB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_22 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0LA_1RE1RG_1RF0LC_1LB0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0RA_1LE1LG_1LF0RC_1RB0LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_23 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RF_0LE1RG_0LB1LE_1RC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD1LF_0RE1LG_0RB1RE_1LC0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4626_24 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LC_1RE1LA_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RC_1LE1RA_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
