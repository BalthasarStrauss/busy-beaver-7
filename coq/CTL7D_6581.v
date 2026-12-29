(* CTL7D_6581.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6581) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LG_0RG0LE_---1LF_1LB0LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RG_0LG0RE_---1RF_1RB0RF_1LA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1LE0RB_1LF0RC_0LA0LG_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LG_1RE0LB_1RF0LC_0RA0RG_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_02 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0LE_---1LC_1RF0LF_0LA0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0RE_---1RC_1LF0RF_0RA0LG_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6581_03 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1LE_0LG0LC_1LA0RB_0LD0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD1RE_0RG0RC_1RA0LB_0RD0RA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6581_04 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RC0LD_1LE0RF_1RF0LE_1LB0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LC0RD_1RE0LF_1LF0RE_1RB0LD_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6581_05 : ~halts (TM_from_str "1RB1LG_1LC0LD_---0LD_1LE0RF_1RF0LE_0LA0RD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---0RD_1RE0LF_1LF0RE_0RA0LD_1LD0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LF0RD_0LG1RE_1RF0LC_0LA---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RF0LD_0RG1LE_1LF0RC_0RA---_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_0RD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_08 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0RD_0RB1RE_1LF1RG_---0LB_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0LD_0LB1LE_1RF1LG_---0RB_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1RB1RF_0RD---_1RA1LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1LB1LF_0LD---_1LA1RG_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6581_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RA0LD_1LE0LC_0LF1LG_1LC0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0LA0RD_1RE0RC_0RF1RG_1RC0LD_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_11 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_1LA1LE_1LA0LE_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_1RA1RE_1RA0RE_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_12 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1RD_0RE0LG_1RC---_1RA0LD_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1LD_0LE0RG_1LC---_1LA0RD_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_13 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_0RA---_1LF1RB_0LA0LF_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_0LA---_1RF1LB_0RA0RF_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_14 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE1LD_0RE0RA_1RC0LC_1RG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE1RD_0LE0LA_1LC0RC_1LG---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_15 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LC0LB_0RE0RA_1RG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RC0RB_0LE0LA_1LG---_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_16 : ~halts (TM_from_str "1RB1RG_0LC0LE_---1LD_1LA0LD_1RF0RF_1RA1LC_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_---1RD_1RA0RD_1LF0LF_1LA1RC_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6581_17 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RC_1RF0LD_0LF1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LC_1LF0RD_0RF1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6581_18 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_1RE0RC_1RF1RD_1RA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_1LE0LC_1LF1LD_1LA0LA_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6581_19 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LC_0RB1LC_0LD1RF_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RC_0LB1RC_0RD1LF_0LA1LF_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
