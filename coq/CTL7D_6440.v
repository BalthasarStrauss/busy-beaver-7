(* CTL7D_6440.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6440) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_01 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LF_1LE0LG_0RF1LA_1LG1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD0RF_1RE0RG_0LF1RA_1RG1LF_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_02 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RG_0RB1LF_1LD---_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LG_0LB1RF_1RD---_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RG_1LE0RD_1LF0LG_0LE1RE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LG_1RE0LD_1RF0RG_0RE1LE_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6440_04 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RA1LD_0LC1LC_1RG1RF_0LD0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1LA1RD_0RC1RC_1LG1LF_0RD0RC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_05 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_0RB1LF_0LG0LB_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_0LB1RF_0RG0RB_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_06 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1LE_0LD1RA_1LF0RB_1LG1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD1RE_0RD1LA_1RF0LB_1RG1RC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_07 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LB_0RA0RG_0RD1RF_1RD1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1RB_0LA0LG_0LD1LF_1LD1LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE1LD_1RA---_0LB0RF_0RG1RF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE1RD_1LA---_0RB0LF_0LG1LF_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD0LC_1RA1RD_1RF1RG_1LD---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LD0RC_1LA1LD_1LF1LG_1RD---_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_1RA0RD_0RA0LF_1LG---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RC_1LA0LD_0LA0RF_1RG---_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_11 : ~halts (TM_from_str "1RB0RF_0RC1LC_0RD1LA_1LE0RF_0LE1RA_1RG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_0LD1RA_1RE0LF_0RE1LA_1LG0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB0LD_1LE0LC_1LF0RG_1RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LB0RD_1RE0RC_1RF0LG_1LA1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_13 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0RB_1RE1LA_1LG0RF_0RG1RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RD0LB_1LE1RA_1RG0LF_0LG1LF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_14 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LE1RD_0RB1RC_1LF0LF_0RD1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RE1LD_0LB1LC_1RF0RF_0LD1RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_15 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_16 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF0RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF0LA_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RC0LD_0RE1LF_0RB1RE_1LD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LC0RD_0LE1RF_0LB1LE_1RD0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RF0LD_0RE1LF_0RB1RE_1LD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LF0RD_0LE1RF_0LB1LE_1RD0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_19 : ~halts (TM_from_str "1RB0RG_1LC1RG_0RF0LD_1LE0LC_0LC1LA_1RA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0LF0RD_1RE0RC_0RC1RA_1LA---_1LA0LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_20 : ~halts (TM_from_str "1RB1LA_0RC1LB_1RD0LB_0RE1RC_1LE0LF_0LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RB_1LD0RB_0LE1LC_1RE0RF_0RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_21 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD1LF_1LE---_0LE1RA_1RG0RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_0LD1RF_1RE---_0RE1LA_1LG0LB_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_22 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LC1RA_1RG0RE_0RF0RD_0RB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0RC1LA_1LG0LE_0LF0LD_0LB1RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_23 : ~halts (TM_from_str "1RB1LC_0LC1RE_---0RD_0RE0LG_1LF1RA_1LG0LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_---0LD_0LE0RG_1RF1LA_1RG0RF_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6440_24 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB---_0RE0RB_1RF0LF_1LF1LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB---_0LE0LB_1LF0RF_1RF1RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
