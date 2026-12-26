(* CTL7D_1942.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1942) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RE0LD_1LC0RG_1RF0RC_1LD1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LE0RD_1RC0LG_1LF0LC_1RD1LD_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_01 : ~halts (TM_from_str "1RB0RF_0LC0LC_---1RD_1LE1RG_1LA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RC_---1LD_1RE1LG_1RA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_02 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE0RC_1RF1LG_1LC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE0LC_1LF1RG_1RC0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_03 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RC1LA_---0LE_1LC0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LC1RA_---0RE_1RC0RB_1RB1LG_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_04 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG1RD_1LE---_1LF0LF_1RA0LE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG1LD_1RE---_1RF0RF_1LA0RE_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_05 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LD1RC_1RA0LE_0LC0LG_1RA---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1RD1LC_1LA0RE_0RC0RG_1LA---_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_06 : ~halts (TM_from_str "1RB0RF_0RC---_1LC1LD_1LE0LC_1RA1RG_0RE1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RC1RD_1RE0RC_1LA1LG_0LE1LG_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_07 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD1RA_0LE0LE_1RF1LD_1LB---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD1LA_0RE0RE_1LF1RD_1RB---_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_08 : ~halts (TM_from_str "1RB0RF_0RC0RC_0RD1RG_1LE1LE_1LF0LD_1RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_0LD1LG_1RE1RE_1RF0RD_1LA0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_09 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RD_0LD1LE_1RA0LE_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LD_0RD1RE_1LA0RE_1LE1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_10 : ~halts (TM_from_str "1RB0RF_0RC1LF_1LD0LC_1LE1LC_0RF0LD_1RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1RD0RC_1RE1RC_0LF0RD_1LG1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1942_11 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LC1RD_---1LE_1LA1LF_1RA0LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RC1LD_---1RE_1RA1RF_1LA0RE_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_12 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1RA_0LE---_1LA1LE_1RB0LE_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD1LA_0RE---_1RA1RE_1LB0RE_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_13 : ~halts (TM_from_str "1RB0RF_1LC---_1LD0LB_1LE0RE_0RA0LB_1LB1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD0RB_1RE0LE_0LA0RB_1RB1LG_1LD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_14 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RE0LD_1LB---_0RA0RC_1RG0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LE0RD_1RB---_0LA0LC_1LG0RG_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_15 : ~halts (TM_from_str "1RB0RF_1LC0LC_0RE1LD_1LB0RC_1RG1RF_0RD1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0LE1RD_1RB0LC_1LG1LF_0LD1LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_16 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD0LB_0RG1RE_1LA0RF_1LB1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD0RB_0LG1LE_1RA0LF_1RB1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_17 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LE1LD_1LC0LA_1RD0LG_1RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RE1RD_1RC0RA_1LD0RG_1LA1LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG1LD_1LE0LD_1LA---_1LC0RC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG1RD_1RE0RD_1RA---_1RC0LC_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_19 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE0LD_0LC0RB_0RF0LC_0RG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE0RD_0RC0LB_0LF0RC_0LG1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LA1LD_1LE---_0RE1LF_0LC1LB_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RA1RD_1RE---_0LE1RF_0RC1RB_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1LD_0LB0RF_1RF1LB_1RC1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1RD_0RB0LF_1LF1RB_1LC1LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0RD_1LF0LE_1LD1LD_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0LD_1RF0RE_1RD1RD_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_23 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RG0LD_1RE1LC_0RA---_1LF1RC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LG0RD_1LE1RC_0LA---_1RF1LC_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1942_24 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1LA1LD_1RA1RE_1RG0LD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1RA1RD_1LA1LE_1LG0RD_0RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
