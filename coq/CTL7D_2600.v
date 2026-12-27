(* CTL7D_2600.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2600) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA1RG_1LA0LA_1LF1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA1LG_1RA0RA_1RF1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RG_1LD1RA_---1LF_0LA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD0LG_1RD1LA_---1RF_0RA0RF_0LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_02 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RF_1LB0RE_1RC0LA_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LF_1RB0LE_1LC0RA_1LG1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_03 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RG_1LB0RE_1RF0LA_1RD---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LG_1RB0LE_1LF0RA_1LD---_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RF_1LE1RC_0LB1LA_0LB1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LF_1RE1LC_0RB1RA_0RB1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LE1RG_1RC0LB_0LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LD_1RE1LG_1LC0RB_0RA1LF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_06 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LE0LA_1RA0LA_0RD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_0RE0RA_1LA0RA_0LD0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_07 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LD1LE_1RF0LE_0LD1LC_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0RD1RE_1LF0RE_0RD1RC_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_08 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RA_0LF0LA_0RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LA_0RF0RA_0LA1RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2600_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC0RD_---1LE_1LA0LA_0LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RC0LD_---1RE_1RA0RA_0RF0LG_1LB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RG_0LA0LE_0RA1LD_1LD---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LG_0RA0RE_0LA1RD_1RD---_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0RA_1RE0RF_1LA1RG_1LE1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0LA_1LE0LF_1RA1LG_1RE1RA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_12 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LG_1RE0LE_1RA1LF_---0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RG_1LE0RE_1LA1RF_---0LG_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_13 : ~halts (TM_from_str "1RB0LF_0LC---_1LD1LC_1RE0LG_1RA0RF_1RC0RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD1RC_1LE0RG_1LA0LF_1LC0LD_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_14 : ~halts (TM_from_str "1RB0LF_0LC0LC_1RG1LD_1RE1LA_1RA0RD_1LC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RC_1LG1RD_1LE1RA_1LA0LD_1RC0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_15 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1LA_0RC1LA_0LA1LE_1LC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LE1RA_0LC1RA_0RA1RE_1RC0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2600_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD0LD_1LA1LD_0RC0RG_0LD1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LD0RD_1RA1RD_0LC0LG_0RD1LE_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2600_17 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD0LD_1LA1LD_0RC0RG_1RB1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LD0RD_1RA1RD_0LC0LG_1LB1LE_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_18 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_0RG0RE_1LC0RC_1RA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_0LG0LE_1RC0LC_1LA0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_19 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD1RG_1LE0LF_0RC1LC_1LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD1LG_1RE0RF_0LC1RC_1RA0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_20 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE1LG_1RB0RF_0LC1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE1RG_1LB0LF_0RC1RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2600_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE1RG_1LA1RF_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE1LG_1RA1LF_1RA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_22 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0RD_1LE0LF_0LE0LA_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0LD_1RE0RF_0RE0RA_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RB_1LE---_1LA1RE_1LE1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1LB_1RE---_1RA1LE_1RE1RF_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2600_24 : ~halts (TM_from_str "1RB0LF_0RC1LB_0LD1RD_0RE0RG_1LF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_0RD1LD_0LE0LG_1RF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
