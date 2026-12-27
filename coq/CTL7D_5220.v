(* CTL7D_5220.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5220) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LA1RD_---1RE_0RB1RC_1LG0LE_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0RA1LD_---1LE_0LB1LC_1RG0RE_1RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE0LD_0LB0LE_1RF1LF_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE0RD_0RB0RE_1LF1RF_1LA0RC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LA_0RA0LC_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RA_0LA0RC_0LC0LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LA_0RA1LF_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RA_0LA1RF_0LC0LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA1LD_1RE0LF_1LG0RA_1RD0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RA1RD_1LE0RF_1RG0LA_1LD0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LF0LD_1LE1LC_0LF1RE_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RF0RD_1RE1RC_0RF1LE_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LB_0RE0LC_0RA1RE_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RB_0LE0RC_0LA1LE_1LG1RC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LF0RG_1RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RF0LG_1LA---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1LE0LG_0RB1RG_1RA---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_1RE0RG_0LB1LG_1LA---_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD1LB_1LE1LG_0LF0RA_0RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD1RB_1RE1RG_0RF0LA_0LA0RF_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RD_1RA1LE_0LB1LB_1RC0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LD_1LA1RE_0RB1RB_1LC0LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_0LE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_0RE1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_12 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LA_1LE1LB_0LF1LG_0RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RA_1RE1RB_0RF1RG_0LA0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_13 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RE_0LA0LC_1LC1RA_1RB0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LE_0RA0RC_1RC1LA_1LB0LG_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_14 : ~halts (TM_from_str "1RB0RG_0LC---_0LA1LD_1RE0LC_0LE1RF_0RG0RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RA1RD_1LE0RC_0RE1LF_0LG0LA_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_15 : ~halts (TM_from_str "1RB0RG_0LC---_0LA1LD_1RE0LC_0RG1RF_0RG0RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RA1RD_1LE0RC_0LG1LF_0LG0LA_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_16 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LA1LD_0LE0LB_0LB1RF_---1RC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1RA1RD_0RE0RB_0RB1LF_---1LC_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_17 : ~halts (TM_from_str "1RB0RG_0LC1RA_---1LD_0LE1LA_1LF0LG_1RA1LB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_---1RD_0RE1RA_1RF0RG_1LA1RB_1LF1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_18 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD1LF_0LD1LE_0LF0LE_1RA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1RD1RF_0RD1RE_0RF0RE_1LA---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_19 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LB_0RA1RE_1RF1RD_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RB_0LA1LE_1LF1LD_0RG---_0RE0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5220_20 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_0LB0LD_1RA0RF_0RE1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_0RB0RD_1LA0LF_0LE1LE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE1LF_1RF0LC_1RB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE1RF_1LF0RC_1LB0LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5220_22 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_0LC1LD_1RF1RE_1RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RE0RD_0RC1RD_1LF1LE_1LA1RG_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0RD_1RA0RE_0LF0LC_1LD0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0LD_1LA0LE_0RF0RC_1RD0LB_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5220_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD1RC_1LE1RA_0LF---_1LG1LF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0LD1LC_1RE1LA_0RF---_1RG1RF_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
