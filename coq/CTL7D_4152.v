(* CTL7D_4152.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4152_00 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD1LB_1RB0RE_---1RF_0RG1RG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LD1RB_1LB0LE_---1LF_0LG1LG_0RC1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_01 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RA0RD_---0RE_1LF1RA_1LA1RD_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LA0LD_---0LE_1RF1LA_1RA1LD_1RF1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_0RE0LF_1LF1RA_0LB1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_0LE0RF_1RF1LA_0RB1LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_0RF1RD_0LC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_0LF1LD_0RC1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_0LE0LD_0RF1RA_1RA---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_0RE0RD_0LF1LA_1LA---_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_06 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RA1RD_---1LE_0LF0LE_1LC1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LA1LD_---1RE_0RF0RE_1RC1RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_07 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RF0LD_1RE0LE_1LB1LB_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LF0RD_1LE0RE_1RB1RB_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_08 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4152_09 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RE0LD_1LC0LB_0RF0RC_1RA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LE0RD_1RC0RB_0LF0LC_1LA0LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_12 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RC_1LE0RB_1LF0LE_0RA0LD_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0LC_1RE0LB_1RF0RE_0LA0RD_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LA_1RE0LC_0RC0RF_1RE1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RA_1LE0RC_0LC0LF_1LE1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LA_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_15 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_16 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1LB1RA_1LF0LE_0LD1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1RB1LA_1RF0RE_0RD1RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4152_17 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LC_1LE1RA_1RF0LE_0RB1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0LD0RC_1RE1LA_1LF0RE_0LB1RE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4152_18 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LD_0LE0LC_1LA1LF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1RD_0RE0RC_1RA1RF_1LG1RC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4152_19 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1RF_---1RE_1RG1LB_1RC0LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1LF_---1LE_1LG1RB_1LC0RF_0LA0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_20 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0LF_1RE0RC_1LF0RA_1LC0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0RF_1LE0LC_1RF0LA_1RC0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_21 : ~halts (TM_from_str "1RB1RG_1RC1RC_1RD1RA_1LE0RF_0RC0LF_1LD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LC_1LD1LA_1RE0LF_0LC0RF_1RD0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_22 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0LA_1LE0RF_1RD---_1LG0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_0LD0RA_1RE0LF_1LD---_1RG0RC_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4152_23 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LA_0LE0LD_1LA0RG_1LE---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RA_0RE0RD_1RA0LG_1RE---_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
