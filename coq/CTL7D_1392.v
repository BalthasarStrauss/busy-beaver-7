(* CTL7D_1392.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1392) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_1LE1LD_1RF1RG_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_1RE1RD_1LF1LG_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RA_1LE1RG_1LA1LE_1LE1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0LA_1RE1LG_1RA1RE_1RE1LC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_1LA0RE_1LD1RB_1LA0LA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_1RA0LE_1RD1LB_1RA0RA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RF_1LE0RD_0LA0LE_0RE1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LF_1RE0LD_0RA0RE_0LE1RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1392_04 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA0RD_1RF1RE_1RC1RD_0RC---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA0LD_1LF1LE_1LC1LD_0LC---_0LC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_05 : ~halts (TM_from_str "1RB0LG_0LB1RC_0RD1RE_1LE1RB_0RF1RB_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_0LD1LE_1RE1LB_0LF1LB_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_06 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LD1RD_---1RE_1LA0RF_1LG1RA_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1RD1LD_---1LE_1RA0LF_1RG1LA_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_07 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_0LC1RF_1RE1RD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_0RC1LF_1LE1LD_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_08 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RG1LD_1LE0LD_0RE0LF_1LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LG1RD_1RE0RD_0LE0RF_1RA---_1LB0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_09 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1LD_1RE0LA_1RB1LF_1RB0LD_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1RD_1LE0RA_1LB1RF_1LB0RD_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_1LA1LC_1RF1LA_1LG1RF_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_---1RD_1RA1RC_1LF1RA_1RG1LF_1LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LD1LC_0RA0LD_1RF---_1RA0RA_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RD1RC_0LA0RD_1LF---_1LA0LA_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_12 : ~halts (TM_from_str "1RB0LG_0LC1LA_1LG1RD_0LE---_1RC0RF_1RE0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1RG1LD_0RE---_1LC0LF_1LE0RF_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_13 : ~halts (TM_from_str "1RB0LG_0LC1RB_---0RD_0RE0LG_1LF1LA_1LG1LB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_---0LD_0LE0RG_1RF1RA_1RG1RB_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1LC_0RE1RF_0RA1RE_---1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1RC_0LE1LF_0LA1LE_---1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_15 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RA_0RE0RF_1LE0LF_0LA0LF_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LA_0LE0LF_1RE0RF_0RA0RF_1LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_16 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD---_1RE0LA_1RF1RC_1LA1RD_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD---_1LE0RA_1LF1LC_1RA1LD_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1392_17 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0RA_1LE0RE_1LB1LF_1LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD0LA_1RE0LE_1RB1RF_1RE0LB_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_18 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RE_1LB1LF_1RD0RE_---0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1RD1LE_1RB1RF_1LD0LE_---0LA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_19 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1LC_1LE0LA_1LF1RD_1LB1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD1RC_1RE0RA_1RF1LD_1RB1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_20 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD---_1RE0RA_1RF0RG_1LA0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD---_1LE0LA_1LF0LG_1RA0RG_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_21 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0LD_1LE0RB_0RA0LF_1LC1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0RD_1RE0LB_0LA0RF_1RC1RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_22 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD0RD_1LE0LG_0LF0LA_0LE---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD0LD_1RE0RG_0RF0RA_0RE---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_23 : ~halts (TM_from_str "1RB0LG_1LC---_1LE0LD_0RE0RG_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RE0RD_0LE0LG_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1392_24 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LD_1RE1LD_0RB1LA_0RG---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RD_1LE1RD_0LB1RA_0LG---_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
