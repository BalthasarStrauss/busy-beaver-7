(* CTL7D_6832.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6832) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_00 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA0RE_0RF0LA_1RD---_1RG1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_1RA0LE_0LF0RA_1LD---_1LG1RF_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RD_0LA1RE_0RB0RF_0RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LD_0RA1LE_0LB0LF_0LG0LB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_02 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD0RD_1LE0LG_0RF1LC_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD0LD_1RE0RG_0LF1RC_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LC1LD_1RE1RG_1RA0RF_---0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RC1RD_1LE1LG_1LA0LF_---0LD_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_04 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_0RE1RF_1LB1RG_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_0LE1LF_1RB1LG_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_05 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_0RE1RF_1LC1RG_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_0LE1LF_1RC1LG_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_1RE1RF_0RF1LD_1LB1RG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_1LE1LF_0LF1RD_1RB1LG_0LC0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LD_1RE0LF_1RA0RD_0LD0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RD_1LE0RF_1LA0LD_0RD0RB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1RF_0RG1RB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1LF_0LG1LB_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6832_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_0LB0RE_0RF---_1LG1RC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RF_0RB0LE_0LF---_1RG1LC_0RD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_10 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_0RE0RG_0LC1LF_0RB0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_0LE0LG_0RC1RF_0LB0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_11 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_1RA0RE_---0RF_0RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_1LA0LE_---0LF_0LB0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_12 : ~halts (TM_from_str "1RB0LC_1LC0LD_---1RB_1LG0RE_1LF0RD_0LD0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_---1LB_1RG0LE_1RF0LD_0RD0RA_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_13 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RE0LD_1LC0LF_0RA1RC_0LB0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LE0RD_1RC0RF_0LA1LC_0RB0LF_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_14 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RE0LD_1LC0LF_0RA1RC_0LB1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LE0RD_1RC0RF_0LA1LC_0RB1RC_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6832_15 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD0LD_0LB1LA_1RF0LG_0RB1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LD0RD_0RB1RA_1LF0RG_0LB1LE_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_16 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE0RD_0RG1RC_1LF0LB_1LA---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE0LD_0LG1LC_1RF0RB_1RA---_1RG1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_17 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1RD_1LA0RB_1LE1LF_---0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1LD_1RA0LB_1RE1RF_---0LG_0LC1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_18 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG0LD_1LE1RD_0RF0LB_---1RC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LG0RD_1RE1LD_0LF0RB_---1LC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_19 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LA1RD_1LB0LG_1RF1LA_0RF0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_0RA1LD_1RB0RG_1LF1RA_0LF0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_20 : ~halts (TM_from_str "1RB0LC_1RC0LF_0RD0LF_0LE0RE_1LA0LG_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_0LD0RF_0RE0LE_1RA0RG_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6832_21 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LC0LF_0RF0RC_0RA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_1RC0RF_0LF0LC_0LA0RG_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6832_22 : ~halts (TM_from_str "1RB0LC_1RC1LF_0LD1LG_0LE1LD_1RF---_1RA0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_0RD1RG_0RE1RD_1LF---_1LA0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6832_23 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RF_1RG0LE_0RA1LB_1LA---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LF_1LG0RE_0LA1RB_1RA---_0LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6832_24 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LD_1LA0RE_1RG1RF_0RC---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RD_1RA0LE_1LG1LF_0LC---_0LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
