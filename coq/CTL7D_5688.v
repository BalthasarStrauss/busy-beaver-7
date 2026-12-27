(* CTL7D_5688.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5688) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD---_1RB1RE_0RB1LF_0LE0LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD---_1LB1LE_0LB1RF_0RE0RG_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1LC1RB_1LC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0LD_0LB0RC_1RC1LB_1RC1RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_02 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RC_1LE1RB_0RE0LA_0LG1LE_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LC_1RE1LB_0LE0RA_0RG1RE_0RE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_03 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA1RC_---0RE_1RC0RG_1LC1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RA1LC_---0LE_1LC0LG_1RC1RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_04 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RF0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LF0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_06 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD0RG_1RE1RC_1LA1LE_---0LC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1LD0LG_1LE1LC_1RA1RE_---0RC_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_07 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RC_---0RE_0RG1LB_1LC1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA1LC_---0LE_0LG1RB_1RC1RG_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_08 : ~halts (TM_from_str "1RB1LF_1LC0LC_0LD1LC_0RE1RG_0RF1LE_---1RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_0RD1RC_0LE1LG_0LF1RE_---1LD_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1RG_1LA0RE_0LG---_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1LG_1RA0LE_0RG---_1LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RC0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_1LB0LA_0RC0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_12 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LE1LD_1RE---_0LB1LF_1LA1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RE1RD_1LE---_0RB1RF_1RA1LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5688_13 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RF0LD_1RE0LC_1LF---_1RD0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0LF0RD_1LE0RC_1RF---_1LD0LG_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_14 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LC0LA_---0RB_1LG0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LE1RD_1RC0RA_---0LB_1RG0RC_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_15 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1LE0RG_0RD1LA_1LE0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1RC_1RE0LG_0LD1RA_1RE0RF_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_16 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LB1LE_1LA0LD_0RC0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RB1RE_1RA0RD_0LC0RG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_17 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RC_1LA1LE_0RB0LD_0RG0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LC_1RA1RE_0LB0RD_0LG0LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_18 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1RA_1LE1RG_---0LF_0RD0LA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1LA_1RE1LG_---0RF_0LD0RA_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RE_1LE---_1LD1RA_1LG0LA_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LE_1RE---_1RD1LA_1RG0RA_0LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_20 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD1RC_0RE0LA_1LF1RA_1LD0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD1LC_0LE0RA_1RF1LA_1RD0RB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_21 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD---_1LE0LG_1LD0RF_0RD1RF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD---_1RE0RG_1RD0LF_0LD1LF_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_22 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_23 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RC_0LA0LE_0RE0LF_0RB---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA1LC_0RA0RE_0LE0RF_0LB---_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5688_24 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LE_1LE1LA_0RF1LC_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RE_1RE1RA_0LF1RC_1RE1LB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
