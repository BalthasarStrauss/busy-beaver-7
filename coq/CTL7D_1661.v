(* CTL7D_1661.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1661) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LG_1LE0LB_0LF1LA_1RC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1RG_1RE0RB_0RF1RA_1LC0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_01 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RD_0RG1LE_0LA1LF_0RG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LD_0LG1RE_0RA1RF_0LG1RA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_02 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_1LF0LA_0LD0RA_1RF0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LG_1RF0RA_0RD0LA_1LF0RE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RE_0LE1LD_1RB0LA_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LE_0RE1RD_1LB0RA_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_04 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LF_1LE1LD_1RF0LC_---0RA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RF_1RE1RD_1LF0RC_---0LA_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_06 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD1RG_1LA1LD_1RF0LA_---0RC_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD1LG_1RA1RD_1LF0RA_---0LC_1LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_07 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_---1LE_0LG1LF_1RB0LA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_---1RE_0RG1RF_1LB0RA_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD---_1LA1LD_1LA0LE_0RG1RG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD---_1RA1RD_1RA0RE_0LG1LG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1LA_0LC---_1LA0LC_0RG0RC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD1RA_0RC---_1RA0RC_0LG0LC_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_10 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA0LF_0RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA0RF_0LG0LA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_11 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LF_1LE1RA_0LA---_1LC0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RF_1RE1LA_0RA---_1RC0RG_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD---_1LE1RG_1LA0LA_1RA0LE_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD---_1RE1LG_1RA0RA_1LA0RE_0LG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RA1LA_1RE1RG_1LA0LC_1RF1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LA1RA_1LE1LG_1RA0RC_1LF1RE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_14 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LE0RD_1RE0LG_1LA0RD_1RG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1RE0LD_1LE0RG_1RA0LD_1LG---_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_15 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1LE0RA_1RG0LF_1LG0LD_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LG_1RE0LA_1LG0RF_1RG0RD_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_16 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA1RC_1LE1RE_0LA0RB_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RA1LC_1RE1LE_0RA0LB_1LG1RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_17 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RA_1LB---_1LA1LG_1RG0LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1LA_1RB---_1RA1RG_1LG0RA_0RA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1661_18 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LB_1LE0RE_0LA1LG_1LG0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RB_1RE0LE_0RA1RG_1RG0RC_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1661_19 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RB_1LE1LG_0LA0LD_1RG---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RD1LB_1RE1RG_0RA0RD_1LG---_0RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1661_20 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD1LE_1LC0LG_0RF---_0RD0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD1RE_1RC0RG_0LF---_0LD0RG_1RA1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_21 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0LD_1RE1LG_1LA0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD0RD_1LE1RG_1RA0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_22 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0LC_1LE0LC_0RA0LD_1RF0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0RC_1RE0RC_0LA0RD_1LF0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_23 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1661_24 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
