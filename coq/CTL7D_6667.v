(* CTL7D_6667.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6667) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_00 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RA0LD_0RE1LG_1RF---_1RG1RC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_0LA0RD_0LE1RG_1LF---_1LG1LC_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_01 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RE_1LA0LF_1RF0LF_1LE0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LE_1RA0RF_1LF0RF_1RE0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_02 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LC_0RA1LC_1LF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RC_0LA1RC_1RF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_03 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_0LE1RA_0LB1LE_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RF_0RE1LA_0RB1RE_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_06 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1LE0LD_1RA0LD_1LG0RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1RE0RD_1LA0RD_1RG0LA_1LF0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RC_1RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LC_1LE0LG_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_08 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RD1RC_1LE0LE_1LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1LD1LC_1RE0RE_1RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0LB_1RE1LB_1RA---_1RG0RE_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0RD0RB_1LE1RB_1LA---_1LG0LE_1RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD1RA_1LE0RB_1LA1LD_0RG1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1LD1LA_1RE0LB_1RA1RD_0LG1LE_---0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LC_1LE1RC_0LG0LF_1LD1RD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RC_1RE1LC_0RG0RF_1RD1LD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RE_1LE0LB_0LF1LE_0LA1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LE_1RE0RB_0RF1RE_0RA1RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_13 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD0LB_0RF1RE_0RD1RE_1RA---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD0RB_0LF1LE_0LD1LE_1LA---_1LB1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6667_15 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LB_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB_0LG1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_16 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LD_1RA1LC_1RF1LE_---1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0RD_1LA1RC_1LF1RE_---1LA_1LC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA1LD_0LB0RC_0RF0RC_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LA1RD_0RB0LC_0LF0LC_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_18 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0LD_1RA0LC_1RA1RF_0RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0RD_1LA0RC_1LA1LF_0LE0LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_19 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0LD_1RA0LC_1RA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0RD_1LA0RC_1LA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_20 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_0LA1RC_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_0RA1LC_1RB0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_21 : ~halts (TM_from_str "1RB1LB_1LC0LD_---1RB_1LG0RE_1LF0RD_1RA0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---1LB_1RG0LE_1RF0LD_1LA0RA_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_22 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RE1RD_0RF0LA_0LF1RC_1LB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_0LE1LD_0LF0RA_0RF1LC_1RB0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6667_23 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_0RC1RE_1RD1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RA_0LC1LE_1LD1LF_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6667_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA1RE_0LA0RB_0LG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RF_1RA1LE_0RA0LB_0RG---_1RB0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
