(* CTL7D_3717.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3717) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LF1RA_0LG0LD_0LE0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RF1LA_0RG0RD_0RE0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3717_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RG_1RF0LE_0LA0RC_---0RA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LG_1LF0RE_0RA0LC_---0LA_0RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RA_1LE0LD_1LA1LC_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1LA_1RE0RD_1RA1RC_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_03 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RC_0RB1RE_1LA0LA_0RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD1LC_0LB1LE_1RA0RA_0LG0LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RB_---0LA_0LF0LD_1RG0LF_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LB_---0RA_0RF0RD_1LG0RF_1RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RE_0RB1RA_1LC0LE_0RD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LE_0LB1LA_1RC0RE_0LD1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3717_06 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC0LC_1RF0RA_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC0RC_1LF0LA_1LG0RA_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RA_1RE1RG_1LF0LE_0RD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LA_1LE1LG_1RF0RE_0LD0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3717_08 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD1LE_1LC0LG_0RF---_0RD0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD1RE_1RC0RG_0LF---_0LD0RG_1RA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_09 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD1LG_1LD0LE_0RE1LA_1LF0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD1RG_1RD0RE_0LE1RA_1RF0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_10 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC1LA_---0RE_0RF1RE_1RG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC1RA_---0LE_0LF1LE_1LG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_11 : ~halts (TM_from_str "1RB1LF_1LC---_1RA0LD_1RE0LG_0RF0LF_1LB0RD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LA0RD_1LE0RG_0LF0RF_1RB0LD_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0LD0LA_0LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0RD0RA_0RG---_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_13 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0LB_0RE0LA_1RG0RA_0RF1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0RB_0LE0RA_1LG0LA_0LF1LD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA0LB_0RA1RF_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LG0RD_1RA0RB_0LA1LF_0RD0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_15 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RA_1RE0RG_1LB1LB_1RD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LA_1LE0LG_1RB1RB_1LD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_16 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_17 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LE_1RE---_1LA0RE_0LC0LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RE_1LE---_1RA0LE_0RC0RG_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_18 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1LF_1LE1RA_1LA0LE_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1RF_1RE1LA_1RA0RE_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3717_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1RF_0LE1RC_1LA0RA_1RE0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD1LF_0RE1LC_1RA0LA_1LE0RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3717_20 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LE_0LC0RC_1LA1LG_0RC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RE_0RC0LC_1RA1RG_0LC0RE_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_21 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_1RE1RG_1LF0RA_0LB1LE_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD---_1LE1LG_1RF0LA_0RB1RE_0LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_22 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0LE_0LE0RG_1LA0LA_0LB1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0RE_0RE0LG_1RA0RA_0RB1RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_23 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RG_1RE0LD_1LA0LF_1LD0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LG_1LE0RD_1RA0RF_1RD0LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3717_24 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD0RG_1RE0RF_1LA1LA_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_0LD0LG_1LE0LF_1RA1RA_1RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
