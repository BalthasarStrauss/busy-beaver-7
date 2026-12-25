(* CTL7D_701.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 701) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_00 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RD0LB_---0RE_1RA0RG_1RG0LB_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LD0RB_---0LE_1LA0LG_1LG0RB_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RD0LB_1RE0RE_1RA0RG_1RD---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LD0RB_1LE0LE_1LA0LG_1LD---_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_02 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RE0LD_1LB---_0RA0RC_1RG0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LE0RD_1RB---_0LA0LC_1LG0RG_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RE1RD_1RG1LB_1LD0LA_1RC---_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LE1LD_1LG1RB_1RD0RA_1LC---_0LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_04 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD0LB_1RE0RF_1RD---_1RA1RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD0RB_1LE0LF_1LD---_1LA1LG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_05 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD0LB_1RE0RF_1RD---_1RA1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD0RB_1LE0LF_1LD---_1LA1LG_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_06 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD1LD_0RE0LG_1RA1LC_0RD1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD1RD_0LE0RG_1LA1RC_0LD1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_701_07 : ~halts (TM_from_str "1RB0RF_1LC0LC_0RF0LD_0LE1LD_1LC0LB_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0LF0RD_0RE1RD_1RC0RB_1LA1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_701_08 : ~halts (TM_from_str "1RB0RF_1LC0LC_0RF1LD_0LE---_1LB0RA_1LE0RG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0LF1RD_0RE---_1RB0LA_1RE0LG_1LG1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_09 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LD0LB_1RE0RB_1RG0RA_0RG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RD0RB_1LE0LB_1LG0LA_0LG---_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_701_10 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LE0LD_0RE1LB_1LF---_1RG1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RE0RD_0LE1RB_1RF---_1LG1LA_0RD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_11 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RB0LD_1RE0LB_1RA1RG_1RD0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LB0RD_1LE0RB_1LA1LG_1LD0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_701_12 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_1LB1LG_0RA0RC_0RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LE1RD_1RB1RG_0LA0LC_0LA1LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_701_13 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_1LB1LG_0RA1LB_0RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LE1RD_1RB1RG_0LA1RB_0LA1LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_14 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RF1LD_1LE0LG_0RE0LB_1RC1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LF1RD_1RE0RG_0LE0RB_1LC1LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_701_15 : ~halts (TM_from_str "1RB0RF_1LC0LD_---0RD_1LF1LE_1RA0RB_1RG1LA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_---0LD_1RF1RE_1LA0LB_1LG1RA_1RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_701_16 : ~halts (TM_from_str "1RB0RF_1LC0LD_---0RD_1RE1LE_1RA1LB_1LF1LG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_---0LD_1LE1RE_1LA1RB_1RF1RG_0LG1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_17 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LA1LA_1LC1RE_0RD0LG_0LE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0RA1RA_1RC1LE_0LD0RG_0RE0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_18 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_19 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_20 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1LB_0LC1RG_---1LD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0RD_0RE1RB_0RC1LG_---1RD_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_21 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1LB_0LC1RG_---1RD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0RD_0RE1RB_0RC1LG_---1LD_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_22 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1LB_0LC1RG_---1RG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0RD_0RE1RB_0RC1LG_---1LG_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_23 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1LD_1RE0RB_0LC1LE_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1RD_1LE0LB_0RC1RE_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_701_24 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
