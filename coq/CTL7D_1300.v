(* CTL7D_1300.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1300) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1300_00 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB0RB_1RE1LD_---0RF_1RG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RB0LB_1LE1RD_---0LF_1LG1RA_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_01 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_0RE0LE_1RA0LF_1RE0LA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_0LE0RE_1LA0RF_1LE0RA_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_02 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0RB_1RE1LC_1LD1RF_0RG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD0LB_1LE1RC_1RD1LF_0LG0RA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1300_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0RB_1RE1LD_---0RF_1LG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD0LB_1LE1RD_---0LF_1RG1RA_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1300_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0RB_1RE1LD_---0RF_1LG1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD0LB_1LE1RD_---0LF_1RG1RA_0RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1300_05 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0RB_1RE1LD_---0RF_1RG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD0LB_1LE1RD_---0LF_1LG1RA_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_06 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD1RB_1RF0LE_---1LA_1LG1RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD1LB_1LF0RE_---1RA_1RG1LD_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_07 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD0RF_0LE0LC_0RA0LF_1LA1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD0LF_0RE0RC_0LA0RF_1RA1RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_08 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RE_0LE1LD_0RF1LA_0LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD0LE_0RE1RD_0LF1RA_0RA0RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_09 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1LB_1LA1LC_1RF0LC_0RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD1RB_1RA1RC_1LF0RC_0LA0LF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_10 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LD_1LA0LC_1RC1RF_0RE0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RD_1RA0RC_1LC1LF_0LE0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_11 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LD_1LA0LC_1RF0RD_1LD1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RD_1RA0RC_1LF0LD_1RD1RB_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_12 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LD_1RA1LC_0RF1LE_1RD0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RD_1LA1RC_0LF1RE_1LD0LC_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_13 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_1LA0LC_1LF0RA_0LD1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RE_1RA0RC_1RF0LA_0RD1RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_14 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_1LB0LE_1LA1LF_0LC---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LB_1RB0RE_1RA1RF_0RC---_1RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_15 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_1LB0LE_1LA1LF_1RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LB_1RB0RE_1RA1RF_1LA---_1RD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_16 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1RB_1LA0LD_1RF---_0RC1RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1LB_1RA0RD_1LF---_0LC1LG_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_17 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD0LC_0LE---_1LF1RE_0RF1LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD0RC_0RE---_1RF1LE_0LF1RA_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_18 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RA_0LE---_1RA1LF_1RG0LF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD1LA_0RE---_1LA1RF_1LG0RF_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_19 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RB_1LE1LF_1RB0LD_1LA1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD1LB_1RE1RF_1LB0RD_1RA1RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_20 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD---_1LA0RE_1LC0LG_1RA0RD_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0RD---_1RA0LE_1RC0RG_1LA0LD_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_21 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD1LE_0LA1LC_1LA0RB_0LA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0RD1RE_0RA1RC_1RA0LB_0RA1LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_22 : ~halts (TM_from_str "1RB1LG_1RC0RF_0RD---_0RE1RA_1LA0LG_1RE1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0LD---_0LE1LA_1RA0RG_1LE1LF_1RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1300_23 : ~halts (TM_from_str "1RB1LG_1RC0RF_0RD0LG_0LE1LB_1LF0LC_1RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0LD0RG_0RE1RB_1RF0RC_1LB1LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1300_24 : ~halts (TM_from_str "1RB1LG_1RC0RF_0RD1RG_0LE---_1RF1LA_1LE1RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0LD1LG_0RE---_1LF1RA_1RE1LB_1RE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
