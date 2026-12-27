(* CTL7D_5652.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5652) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_00 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RE0LD_0RC---_1LF1RE_1RD1LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LE0RD_0LC---_1RF1LE_1LD1RB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_0LC0LB_1LA0RG_0RA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_0RC0RB_1RA0LG_0LA1LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_02 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RF_0LF1RA_1LD0LA_0RB0LG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LF_0RF1LA_1RD0RA_0LB0RG_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_03 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0RF0LE_0LD0LC_0LA0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0LF0RE_0RD0RC_0RA0LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_04 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RF1LE_0LB1LG_1RA0RC_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LF1RE_0RB1RG_1LA0LC_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_05 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LG1LD_1LE---_1LA0LB_1RG0LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1RG1RD_1RE---_1RA0RB_1LG0RD_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5652_06 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RD1LD_1RE0LG_1RA0RF_0LD0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LD1RD_1LE0RG_1LA0LF_0RD0RC_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_07 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LG_1LE0LB_0RA0LC_0RG0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD0RG_1RE0RB_0LA0RC_0LG0LA_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_08 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RF_1LE1LA_0LE1RA_1LF0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LF_1RE1RA_0RE1LA_1RF0LG_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LB0RD_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RB0LD_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_10 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0LA_1LE0RG_0RA1LB_---1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0RA_1RE0LG_0LA1RB_---1LG_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_11 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB1LD_0LD1RA_1LE0RA_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RB1RD_0RD1LA_1RE0LA_0LG0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_12 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RG1LF_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LG1RF_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_13 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RB_0LD1RA_1LE0RA_0RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LB_0RD1LA_1RE0LA_0LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_14 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA---_0LD1LE_0LE1RA_0RF0RG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1RA---_0RD1RE_0RE1LA_0LF0LG_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_15 : ~halts (TM_from_str "1RB0RF_1LC---_0LA0LD_1LE0RG_0RF0RA_1LB1RD_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA0RD_1RE0LG_0LF0LA_1RB1LD_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_16 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD1RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5652_17 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE0LD_0RB0LC_0RF0LG_1RB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE0RD_0LB0RC_0LF0RG_1LB1LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0RE0LG_---0RF_1RA0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0LE0RG_---0LF_1LA0RG_0RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RF0LD_1LE1LG_1LB---_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LF0RD_1RE1RG_1RB---_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5652_20 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_1LE0LB_0RA0LC_1RG---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_1RE0RB_0LA0RC_1LG---_0LE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_21 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_0LD0LE_0RE1LB_0LA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_0RD0RE_0LE1RB_0RA0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_22 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RA_1LE0LD_0LF0LF_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LA_1RE0RD_0RF0RF_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5652_23 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RF0LD_1RE1LG_1RC---_1LE1RD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RG_0LF0RD_1LE1RG_1LC---_1RE1LD_0LA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5652_24 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LD1RE_1LD1RB_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RD1LE_1RD1LB_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
