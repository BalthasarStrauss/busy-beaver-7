(* CTL7D_5139.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5139) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_00 : ~halts (TM_from_str "1RB1LF_1LC1LG_0LD1RD_1RG0LE_1LA0RF_1LB0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_0RD1LD_1LG0RE_1RA0LF_1RB0LB_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1LG1LE_0LB0LF_0LD0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LA_1RG1RE_0RB0RF_0RD0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1LG1LE_0LB0LF_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LA_1RG1RE_0RB0RF_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_03 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RG_0LE0LE_1LE1LA_1RD---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0LD0LG_0RE0RE_1RE1RA_1LD---_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_04 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD0RE_0LA1LD_1RD1RA_---0LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD0LE_0RA1RD_1LD1LA_---0RG_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_05 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LC1RD_1RE1RG_1LA1RE_1LE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0RC1LD_1LE1LG_1RA1LE_1RE0RA_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_06 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0LE_1LE1RD_1RA1LC_1RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0RE_1RE1LD_1LA1RC_1LD1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5139_07 : ~halts (TM_from_str "1RB1LG_0LC0LD_0RE1LA_---1RC_0LF0RE_1RA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_0LE1RA_---1LC_0RF0LE_1LA0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_08 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RE_1LE0LF_1RF0LA_1LA0RE_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LE_1RE0RF_1LF0RA_1RA0LE_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_09 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_1RE0LB_1LC0RA_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RF_1LE0RB_1RC0LA_1RA0RF_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_10 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD1RA_0RE0LG_1RF---_1LC0LC_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD1LA_0LE0RG_1LF---_1RC0RC_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_11 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD---_1LD0LE_1LF0LA_1RB1RD_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD---_1RD0RE_1RF0RA_1LB1LD_0RE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD---_1LD0LE_1LF0LA_1RB1RD_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD---_1RD0RE_1RF0RA_1LB1LD_1RG1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_13 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0LF_1RE1RC_1LC0RD_1LD1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0RF_1LE1LC_1RC0LD_1RD1RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_14 : ~halts (TM_from_str "1RB1LG_1LC0LB_---0LD_1RE0LB_0RF1RA_0RG1RD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_---0RD_1LE0RB_0LF1LA_0LG1LD_1RG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_15 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD0RB_0RE0LB_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD0LB_0LE0RB_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_16 : ~halts (TM_from_str "1RB1LG_1LC1LG_---0RD_1LF0LE_1LD1LB_1RG1LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_---0LD_1RF0RE_1RD1RB_1LG1RC_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RA0LD_1LE0RF_0LC0LA_1RD1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1LA0RD_1RE0LF_0RC0RA_1LD1LB_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_18 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RA1LD_1RE0LF_1RA0RC_0LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LA1RD_1LE0RF_1LA0LC_0RA0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5139_19 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0LD_0LF0RE_0RA1LC_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0RD_0RF0LE_0LA1RC_1RA0RC_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_20 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0RE_0LE0RB_0LF1LE_0LA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0LE_0RE0LB_0RF1RE_0RA0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_21 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LC0LF_1RA0RB_1LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RC0RF_1LA0LB_1RG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5139_22 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD1LE_1LE0RA_1LF0LC_0LG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD1RE_1RE0LA_1RF0RC_0RG0RB_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_23 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD0LE_1LC---_0RA0LF_1LG0LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1RD0RE_1RC---_0LA0RF_1RG0RA_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5139_24 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LG0RD_1LF0LE_1LD1LF_0RA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RG0LD_1RF0RE_1RD1RF_0LA1RC_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
