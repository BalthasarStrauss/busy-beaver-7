(* CTL7D_5582.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5582) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5582_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LE1RD_0RF0RB_0RD0LC_1RA---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RE1LD_0LF0LB_0LD0RC_1LA---_1LC1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_01 : ~halts (TM_from_str "1RB0RB_1RC0LA_0LD0RB_1LF0RE_1RD---_0LG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_0RD0LB_1RF0LE_1LD---_0RG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_02 : ~halts (TM_from_str "1RB0RB_1RC0LA_0RD1RA_0LD0RE_1LF---_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_0LD1LA_0RD0LE_1RF---_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_03 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LE_1LG1LC_1LF0RA_1RE1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RE_1RG1RC_1RF0LA_1LE1RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_04 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA0RE_1LE1RB_1LC1LF_0LG---_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RA0LE_1RE1LB_1RC1RF_0RG---_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_05 : ~halts (TM_from_str "1RB0RC_1LA1RC_1LE0RD_0LC1RB_1LF1RD_1LG0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LC_1RE0LD_0RC1LB_1RF1LD_1RG0RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_06 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RA1LD_1RE0LB_1LG0RF_1LB1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LA1RD_1LE0RB_1RG0LF_1RB1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5582_07 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE0LD_0RB1RB_0RD1LF_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE0RD_0LB1LB_0LD1RF_1RG1RA_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1LB1LE_0LG0LD_1LB0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1RB1RE_0RG0RD_1RB0LF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_09 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LB1LD_0RE0LE_1LF1RE_---1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RC_1RB1RD_0LE0RE_1RF1LE_---1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_10 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_1RE0LE_0LA1LF_1LG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_1RB1LC_1LE0RE_0RA1RF_1RG1RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_1LE0RF_0RD0RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_1RE0LF_0LD0LG_0LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_12 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_0RB1RD_1LG0RA_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_0LB1LD_1RG0LA_1RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_13 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RF1RD_0RA0RE_1LC---_1LB1RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LF1LD_0LA0LE_1RC---_1RB1LC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_14 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RE---_1LF0RG_0LE1RB_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LE---_1RF0LG_0RE1LB_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_15 : ~halts (TM_from_str "1RB0RD_1LC1LG_---0LD_1LE1RD_1RF1LB_1LD1RA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_---0RD_1RE1LD_1LF1RB_1RD1LA_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5582_16 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_1RE0LG_1RA0RF_1RD---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_1LE0RG_1LA0LF_1LD---_0RC0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_17 : ~halts (TM_from_str "1RB0RD_1LC1RE_1RF1LD_1LA1LC_1RA0RC_---0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1LF1RD_1RA1RC_1LA0LC_---0RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_18 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF1RF_0RB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF1LF_0LB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_19 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RG_---1LE_0RB1LF_1RA1LD_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD0LG_---1RE_0LB1RF_1LA1RD_1RG0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_20 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RE_0LG0LE_1LF0RG_0RB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA0LE_0RG0RE_1RF0LG_0LB0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_21 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RA0LD_1LC1RE_0RF---_1LB1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LA0RD_1RC1LE_0LF---_1RB1LE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_22 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1RB_1LE1RA_0LF0LE_0RG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1LB_1RE1LA_0RF0RE_0LG0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_23 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RC_0LA1LF_0RC---_1LB0LB_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LC_0RA1RF_0LC---_1RB0RB_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5582_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LG1LD_0LE0RF_1LA0RE_1LE0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RG1RD_0RE0LF_1RA0LE_1RE0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
