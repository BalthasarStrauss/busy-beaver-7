(* CTL7D_3072.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3072) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_00 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RG_0LE1LE_1RF1LD_0RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LG_0RE1RE_1LF1RD_0LA0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RB_0RF0LA_0LD0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LB_0LF0RA_0RD0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LD_1LA0LB_0LD0LF_1LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RD_1RA0RB_0RD0RF_1RE1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3072_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1LA---_1LA1LF_1LE0LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1RA---_1RA1RF_1RE0RA_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RG_---1LE_1RF0LF_1RA0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LG_---1RE_1LF0RF_1LA0RE_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RC_1RB0LA_1LA1LF_0LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LC_1LB0RA_1RA1RF_0RG1LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RG_---1LA_0LF1LD_1RC0LF_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD1LG_---1RA_0RF1RD_1LC0RF_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LD_0LE0LC_1RE1LB_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RD_0RE0RC_1LE1RB_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_---1LA_1RA0LA_0RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_---1RA_1LA0RA_0LG1LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RE_1LA0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LE_1RA0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LE_1LA1RG_1LD1LB_1LE0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RE_1RA1LG_1RD1RB_1RE0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3072_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LF_---1RA_0RC1LE_0RB1LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0RF_---1LA_0LC1RE_0LB1RG_1LD1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_12 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RF_1LB0RE_1RC0LA_0RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LF_1RB0LE_1LC0RA_0LG0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LD_1LE0RG_1LB0RA_0RC1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RD_1RE0LG_1RB0LA_0LC1RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE---_0RF1LG_1LA0LF_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE---_0LF1RG_1RA0RF_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_15 : ~halts (TM_from_str "1RB0LF_0LC---_1LF1RD_1LD0RE_1RB1RC_0LA1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RF1LD_1RD0LE_1LB1LC_0RA1RG_1RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_16 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LD_0LE0RG_1LF---_1LC1LA_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0LG1RD_0RE0LG_1RF---_1RC1RA_1RF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_17 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA1LF_---0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA1RF_---0LG_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_18 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RC_1RE1RG_1RF1LE_1LE0LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0RD1LC_1LE1LG_1LF1RE_1RE0RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_19 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1RE1LF_0RG1LF_0LD0RA_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1LE1RF_0LG1RF_0RD0LA_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_20 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC0RB_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC0LB_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_21 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RG_1LE0RE_0LF0LF_1RA0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LG_1RE0LE_0RF0RF_1LA0RA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_22 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE1RG_0LF---_1RA0LA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE1LG_0RF---_1LA0RA_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3072_23 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1LE1RB_1LA---_1RB0LC_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1RE1LB_1RA---_1LB0RC_0LG0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3072_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LF_1LE1LD_0RA1RA_1RE0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RF_1RE1RD_0LA1LA_1LE0RC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
