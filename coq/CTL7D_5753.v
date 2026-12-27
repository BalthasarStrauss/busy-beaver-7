(* CTL7D_5753.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5753) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LB0RD_1RC0LA_1LE1LF_1RD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RB0LD_1LC0RA_1RE1RF_1LD0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1RG_1RE---_1LB1RA_1RC1LB_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD1LG_1LE---_1RB1LA_1LC1RB_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_02 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_03 : ~halts (TM_from_str "1RB0LB_1LC0RA_0RF0LD_1LE0LG_0RF1LB_1RF1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_0LF0RD_1RE0RG_0LF1RB_1LF1LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0RB_1LE1RD_1LF0LB_1LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0LB_1RE1LD_1RF0RB_1RG0RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA1LB_0LC0LD_1RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA1RB_0RC0RD_1LB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5753_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RF_1LA0RE_0RD0LA_0RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1LF_1RA0LE_0LD0RA_0LA1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_07 : ~halts (TM_from_str "1RB0LC_0LA0LA_1LD1LB_1LE---_1LF0RF_1RG0RE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RA_1RD1RB_1RE---_1RF0LF_1LG0LE_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_08 : ~halts (TM_from_str "1RB0LC_0LB1LA_1LD0LB_1LE---_1LF0RF_1RG0RE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1RD0RB_1RE---_1RF0LF_1LG0LE_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5753_09 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RG1LD_0LE0LG_1LF0LA_0RB---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1LG1RD_0RE0RG_1RF0RA_0LB---_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_10 : ~halts (TM_from_str "1RB0LC_0LC1RA_1LG1LD_0RB0LE_0LF1LE_1RD0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_1RG1RD_0LB0RE_0RF1RE_1LD0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LG_0RB0LF_1LA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RG_0LB0RF_1RA---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RB1LF_0RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RG_0LB1RF_0LD---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RG_1LE0LF_0RB0LF_1LA1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LG_1RE0RF_0LB0RF_1RA1RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LG_0RB0LF_1LA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RG_0LB0RF_1RA---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_15 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD0RG_1LE---_1LF0LE_0LA0LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD0LG_1RE---_1RF0RE_0RA0RG_1LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5753_16 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LC_0RE0RG_0LB1RF_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RC_0LE0LG_0RB1LF_0LD1LA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5753_17 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RG_0LB1RF_1LE0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE0LG_0RB1LF_1RE0LD_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5753_18 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_1RE0RF_0LF0LD_1RG1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_1LE0LF_0RF0RD_1LG1RA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_19 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_1LC0LF_0RA1RE_0LA0LG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_1RC0RF_0LA1LE_0RA0RG_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_20 : ~halts (TM_from_str "1RB0LC_1LC---_0RF1LD_1RE0LG_1LE0RF_1RA1RF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LF1RD_1LE0RG_1RE0LF_1LA1LF_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5753_21 : ~halts (TM_from_str "1RB0LC_1LC0LG_0RD0LB_1LA0RE_0RF---_0RG1RD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0LD0RB_1RA0LE_0LF---_0LG1LD_0RA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RG_1LA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LG_1RA0LE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_23 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LG0RD_1RA1RE_1LF1RF_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RG0LD_1LA1LE_1RF1LF_0RA0RE_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5753_24 : ~halts (TM_from_str "1RB0LC_1LC1RC_1RG0LD_1LE0LC_0RF0LC_1RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_1LG0RD_1RE0RC_0LF0RC_1LA0LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
