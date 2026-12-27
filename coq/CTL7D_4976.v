(* CTL7D_4976.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4976) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LE_1LE1RC_1RA0LC_1RG0RE_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RE_1RE1LC_1LA0RC_1LG0LE_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_01 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD---_1RE1LE_0LF0RA_1LG1RF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD---_1LE1RE_0RF0LA_1RG1LF_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_02 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_---1LB_1RA1LF_0RC0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1LE_---1RB_1LA1RF_0LC0RG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_03 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RA_1LE0LD_1LB0LG_0RG---_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LA_1RE0RD_1RB0RG_0LG---_1RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RG_1LE1RB_1LB0LA_0LD---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LG_1RE1LB_1RB0RA_0RD---_0LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_05 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0LG_0LE1LD_1RF0LC_1RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0RG_0RE1RD_1LF0RC_1LA0RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_06 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0RE_1RA1LC_0LF0LC_1LG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0LE_1LA1RC_0RF0RC_1RG1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_07 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD1RG_1RC1LE_1LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD1LG_1LC1RE_1RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_08 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RA_1LE1LD_1RC0LD_1LF0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LA_1RE1RD_1LC0RD_1RF0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_09 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RG_1RE1LD_1RF0LE_1RA1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LG_1LE1RD_1LF0RE_1LA1RA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_10 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RB_1RB0LE_1LG1RF_1LF0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LB_1LB0RE_1RG1LF_1RF0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_11 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD1RA_1RE1RD_1LB0LB_1LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD1LA_1LE1LD_1RB0RB_1RB1LG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_12 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1LB1LE_1RG0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1RB1RE_1LG0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_13 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LD1RC_1RA1RE_1LF0RE_0LF0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1RD1LC_1LA1LE_1RF0LE_0RF0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_14 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LF1LD_1RD0LE_1RA0LC_1RA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1RF1RD_1LD0RE_1LA0RC_1LA1RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_15 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_16 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_17 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA1LD_1RD0LE_1RA0LF_1LC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA1RD_1LD0RE_1LA0RF_1RC1RD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_18 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LG0RD_1LE0RA_1LF---_1LB0RB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RG0LD_1RE0LA_1RF---_1RB0LB_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_19 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1LB_1RE0LA_0LB0RF_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1RD1RB_1LE0RA_0RB0LF_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4976_20 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RC_1LE1RB_1LF0LE_1RB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LC_1RE1LB_1RF0RE_1LB0RC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4976_21 : ~halts (TM_from_str "1RB0RG_0LC1RG_0RE0LD_1LC1LD_1RA0LF_1RC---_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LG_0LE0RD_1RC1RD_1LA0RF_1LC---_0RF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_22 : ~halts (TM_from_str "1RB0RG_0RC---_1LC1RD_1LF0LE_1RC0LD_1RA1LD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RC1LD_1RF0RE_1LC0RD_1LA1RD_0LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4976_23 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE0LB_0LA0LD_1RA0RD_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1RE0RB_0RA0RD_1LA0LD_1LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4976_24 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LA_1LE1RF_1LB0LE_0RA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RA_1RE1LF_1RB0RE_0LA---_0RC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
