(* CTL7D_4563.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4563) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4563_00 : ~halts (TM_from_str "1RB1RA_0RC0RD_0RD0LB_0LE0RA_1LF---_1LG0RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0LD0RB_0RE0LA_1RF---_1RG0LG_0RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0RE0LE_0LB0LF_1LG0RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_0LE0RE_0RB0RF_1RG0LE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4563_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LE1RF_1RF0LC_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RE1LF_1LF0RC_0LC0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE1LD_0LC0RF_0LF0RA_---1LB_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE1RD_0RC0LF_0RF0LA_---1RB_0LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_04 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_0LF0RE_---1LC_0RB1LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LA_0RF0LE_---1RC_0LB1RF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0LA1LE_0RF0LG_0RC1RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0RA1RE_0LF0RG_0LC1LF_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4563_06 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LG0LD_0RD1RE_1RF---_0RB0RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RG0RD_0LD1LE_1LF---_0LB0LG_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0RD_1LA0LE_1LE0LF_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1LD0LD_1RA0RE_1RE0RF_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_08 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RF_1LE0LF_1LA0LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD1LF_1RE0RF_1RA0RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD0RE_0LA1LG_1LA0LF_1LF0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1LD0LE_0RA1RG_1RA0RF_1RF0RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_10 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0LC_1LA---_0LE1LC_0RF0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD0RC_1RA---_0RE1RC_0LF0LG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_11 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LG_0RA0LF_1RC0RE_0LA---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RG_0LA0RF_1LC0LE_0RA---_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD0LC_0LE---_1LF0LB_0LG1LA_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD0RC_0RE---_1RF0RB_0RG1RA_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_13 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE1LD_1LC---_0RA0LA_0RB0RF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE1RD_1RC---_0LA0RA_0LB0LF_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE1LD_1LC---_0RA0LA_0RB0RF_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE1RD_1RC---_0LA0RA_0LB0LF_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4563_15 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RC1RD_1RE---_0RF0RG_1LG0LC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_0LC1LD_1LE---_0LF0LG_1RG0RC_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4563_16 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RF_1LE0LD_0RA0LC_1LE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LF_1RE0RD_0LA0RC_1RE1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4563_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0RE0LC_1RF1LC_0RB1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0LE0RC_1LF1RC_0LB1RE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
