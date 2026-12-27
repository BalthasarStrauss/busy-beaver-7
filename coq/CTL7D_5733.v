(* CTL7D_5733.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5733) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LE1LD_1RA0LE_0RA1LF_1LF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0RE1RD_1LA0RE_0LA1RF_1RF1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_01 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RF_1LE0LA_0LF0LF_0RB0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LF_1RE0RA_0RF0RF_0LB0RG_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RF_1RG0LE_0RG1LF_0LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RD0LF_1LG0RE_0LG1RF_0RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_03 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1LC_1LB0RA_0LB1LF_1LG---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1RC_1RB0LA_0RB1RF_1RG---_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_0RE1LB_0RG1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LA_1LC0RE_0LE1RB_0LG1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD1RA_---0RE_1LE1LB_0RB0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_0RD1LA_---0LE_1RE1RB_0LB0RG_1RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_06 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RC1LD_1RA1LF_1RD0LG_0LC0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_0LC1RD_1LA1RF_1LD0RG_0RC0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_07 : ~halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1RA0LF_1RA0LG_1RD1LC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_---1RD_1LA0RF_1LA0RG_1LD1RC_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_08 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LE_1LC0RG_1LF0RC_1RD1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RE_1RC0LG_1RF0LC_1LD1RE_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5733_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD0LG_1LA---_1LF0RE_0LF1RB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1LD0RG_1RA---_1RF0LE_0RF1LB_1RG1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_10 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LC0LF_1RA0RB_0LD0RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1RC0RF_1LA0LB_0RD0LF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE---_1LA0LF_0LC0RA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE---_1RA0RF_0RC0LA_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE---_1LA0LF_0LC0RA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE---_1RA0RF_0RC0LA_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LG0LD_0RE0LF_1RA0LD_1LB0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RG0RD_0LE0RF_1LA0RD_1RB0LC_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RC0RD_1RA0LE_1LF---_1LB0LB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LC0LD_1LA0RE_1RF---_1RB0RB_0LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RG0LD_1LE1LF_0RA0RC_0RF0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LG0RD_1RE1RF_0LA0LC_0LF0RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5733_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RE0LD_1LC1LD_1RF0RA_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LE0RD_1RC1RD_1LF0LA_---0LG_1LB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LE0LD_1RA0LC_0LF1RG_0RD0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RE0RD_1LA0RC_0RF1LG_0LD0LF_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5733_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1LC_0RE0LC_0RA1RE_---1RG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD1RC_0LE0RC_0LA1LE_---1LG_0RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5733_19 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RG_1LA0RC_1LC1LF_1RG0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LG_1RA0LC_1RC1RF_1LG0RE_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_20 : ~halts (TM_from_str "1RB1RE_1RC0LD_0RD0RG_1RE1LA_1LD0RF_1RC---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_0LD0LG_1LE1RA_1RD0LF_1LC---_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_21 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RD_0RE0LA_1LC1RA_1LG1RE_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD0LD_0LE0RA_1RC1LA_1RG1LE_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_22 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0RE1LB_0RA0RF_1RG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1LE1RD_0LE1RB_0LA0LF_1LG---_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_23 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1LE_0LC---_0RA1LG_1RA0LB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD1RE_0RC---_0LA1RG_1LA0RB_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5733_24 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD---_0LD1RA_1LG1LA_1LC0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD---_0RD1LA_1RG1RA_1RC0LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
