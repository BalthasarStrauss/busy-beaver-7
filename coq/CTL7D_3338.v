(* CTL7D_3338.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3338) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_00 : ~halts (TM_from_str "1RB1RE_1RC1LC_1RD0LF_0LD1RE_1LB0RG_0LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_1LD0RF_0RD1LE_1RB0LG_0RA0RC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_01 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD1RA_0RE0LD_0RA0LG_0LC0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD1LA_0LE0RD_0LA0RG_0RC0RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_02 : ~halts (TM_from_str "1RB1RF_0LC0LD_0RA1LA_0LE1LD_0LF0RD_1RG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_0LA1RA_0RE1RD_0RF0LD_1LG0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_03 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RD1LD_1RE0LG_1LE0LA_1RA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LB_0LD1RD_1LE0RG_1RE0RA_1LA---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_04 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_0RE0LB_1LD1RA_0RG---_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_0LE0RB_1RD1LA_0LG---_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_05 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RD0LB_1LB1RE_1RA1LB_0RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1LD0RB_1RB1LE_1LA1RB_0LG0LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_06 : ~halts (TM_from_str "1RB1RF_0RC0LD_0RD0RG_1LD0LE_0LA1RC_0RB---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_0LD0LG_1RD0RE_0RA1LC_0LB---_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_07 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RG_1LE1LA_1RD0LB_0RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LG_1RE1RA_1LD0RB_0LD0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_08 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_1LE1LA_1RC0LD_0LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LA_1RE1RA_1LC0RD_0RD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RF_1LE0LE_1RB0LD_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LF_1RE0RE_1LB0RD_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_10 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RA_0LE---_1LG1LF_0LE0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD0LA_0RE---_1RG1RF_0RE0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_11 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD0RA_0RE0LB_1LF---_1RG0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD0LA_0LE0RB_1RF---_1LG0LG_1RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_12 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_---0RE_0RF1RE_1RG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RC1RA_---0LE_0LF1LE_1LG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_13 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LD0LC_1LE1LD_1RA0LC_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_0RD0RC_1RE1RD_1LA0RC_0LG1LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_14 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RE0RD_1LA1LD_1LD---_0RG0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1LE0LD_1RA1RD_1RD---_0LG0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_15 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1LE1RD_1RC0LC_1RA0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1RE1LD_1LC0RC_1LA0LG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_16 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_1RE0RF_---1RD_0RF1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_1LE0LF_---1LD_0LF1LG_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_17 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_1RE1RC_0RA1RE_1RG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_1LE1LC_0LA1LE_1LG0LE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3338_18 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LE1LD_1LB1LE_0RA1LF_0RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0RE1RD_1RB1RE_0LA1RF_0LG0LD_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_19 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1LB_1RE0LC_1RG0RF_0LE0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD1RB_1LE0RC_1LG0LF_0RE0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_20 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LE0LD_1LB---_1RF0LC_1LG0RF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RE0RD_1RB---_1LF0RC_1RG0LF_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3338_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LB_1LF1RE_1RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RB_1RF1LE_1LB0RG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE1LD_0LB0RF_1LF1LG_1LA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RE1RD_0RB0LF_1RF1RG_1RA0LA_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3338_23 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LF1LD_1LE---_1RF0LC_0RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RF1RD_1RE---_1LF0RC_0LA0RG_1RF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3338_24 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RF0LD_1RE0LE_1LB0LD_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LF0RD_1LE0RE_1RB0RD_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
