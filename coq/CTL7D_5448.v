(* CTL7D_5448.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5448) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_00 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0RD_1LD0RC_1LB0RG_0LB1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0LD_1RD0LC_1RB0LG_0RB1RA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_01 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD0RC_1LA1RC_---0LF_1LG0LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1LD0LC_1RA1LC_---0RF_1RG0RA_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_02 : ~halts (TM_from_str "1RB0LB_1LC1RA_1RE1LD_1LE1LF_0RB---_0LG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_1LE1RD_1RE1RF_0LB---_0RG0RC_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5448_03 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD1RA_1RE1LA_1LB0RF_---1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD1LA_1LE1RA_1RB0LF_---1LG_0LE1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_04 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RD1LD_1RE0LG_1RF0LB_1RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LD1RD_1LE0RG_1LF0RB_1LB1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE1LG_0RB0LF_1LA---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE1RG_0LB0RF_1RA---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_06 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LG_1LE0LF_0RC1RF_1LA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RG_1RE0RF_0LC1LF_1RA1RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5448_07 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RF_0LE0LD_0RB1LD_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1LF_0RE0RD_0LB1RD_0LA0LG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_08 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD1LG_1RE0LF_---1RA_0LA0LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD1RG_1LE0RF_---1LA_0RA0RE_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5448_09 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE1RG_0LB1RF_0RD0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE1LG_0RB1LF_0LD0RF_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_10 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE1RG_0LB1RF_1LE0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE1LG_0RB1LF_1RE0LD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_11 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_1LE---_1LF1RG_1RE0LA_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RD1RC_1RE---_1RF1LG_1LE0RA_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_12 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD0LF_1RE---_0RA1RB_0LG0LA_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_0LD0RF_1LE---_0LA1LB_0RG0RA_0LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LF1LD_0LE1LG_1RA0LB_0RF1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0RF1RD_0RE1RG_1LA0RB_0LF1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_---1LG_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA0RF_---1RG_0LG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_15 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1RA_0LE0LD_1LF0LB_1RE1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD1LA_0RE0RD_1RF0RB_1LE1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_16 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_1RB0LE_---0LF_1LG0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_1LB0RE_---0RF_1RG0LC_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_17 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LF_---0LE_0RE1RC_1RG1LA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RF_---0RE_0LE1LC_1LG1RA_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_18 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RC_1LE1LF_1RE1RC_0LG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LC_1RE1RF_1LE1LC_0RG1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_19 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RB_---1LE_1LF1LG_1RD1RC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RA0LB_---1RE_1RF1RG_1LD1LC_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_20 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RD1LC_1LA0LE_---0RF_1RG0LC_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LD1RC_1RA0RE_---0LF_1LG0RC_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_21 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RB_1LE0RC_0LF0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1LB_1RE0LC_0RF0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_22 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE0RA_1RA1LF_0LA1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE0LA_1LA1RF_0RA1RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_23 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD1RB_0LE1LF_1LG0RA_0RC1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD1LB_0RE1RF_1RG0LA_0LC1RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5448_24 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RF_0LE0RA_1RA1LF_0LA1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LF_0RE0LA_1LA1RF_0RA1RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
