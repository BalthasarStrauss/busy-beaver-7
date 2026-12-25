(* CTL7D_669.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 669) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG0LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE1LG_0LA0RA_1LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1LE1RG_0RA0LA_1RA1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1RE0RD_0LA0RA_1LA1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1LE0LD_0RA0LA_1RA1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LD0RG_1LE---_0LA1LA_1LD1LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0RD0LG_1RE---_0RA1RA_1RD1RF_0LE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE1LD_1RA1RF_1RG1LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE1RD_1LA1LF_1LG1RA_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0LE_0LE0RF_1RC0LC_1LA1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0RE_0RE0LF_1LC0RC_1RA1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LG_1LE---_1LA1RE_1LE1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RG_1RE---_1RA1LE_1RE1RF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LB0RD_1RC1LD_1LE0LF_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RB0LD_1LC1RD_1RE0RF_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_08 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD---_1LB0RE_0LB1RA_0LE1LG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD---_1RB0LE_0RB1LA_0RE1RG_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_09 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1RG0RF_0RD1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1LG0LF_0LD1RC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_10 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1LE_0LE1LB_1LA0LB_0LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1RE_0RE1RB_1RA0RB_0RG0LA_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0LE_0LC0LA_1RF1LE_1RA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0RE_0RC0RA_1LF1RE_1LA0RG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LE_1LB0RG_1RA0LC_0LE1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RE_1RB0LG_1LA0RC_0RE1RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_13 : ~halts (TM_from_str "1RB0LF_1LC---_1LG0LD_1RE0RF_1RC1LA_0RG0LE_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RG0RD_1LE0LF_1LC1RA_0LG0RE_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_14 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RF0RE_1RA1RG_1LC0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD0RB_1LF0LE_1LA1LG_1RC0LC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_15 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RC1LD_0LE0RE_1RA0LA_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LC1RD_0RE0LE_1LA0RA_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_16 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RF0LD_1RE0LA_0RC---_1LA1RG_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LF0RD_1LE0RA_0LC---_1RA1LG_0RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_17 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LF0LD_1RE1LA_0RC0RD_1RG1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RF0RD_1LE1RA_0LC0LD_1LG1RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_669_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA0RD_1LF1RE_0RB1RG_1LA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA0LD_1RF1LE_0LB1LG_1RA0RD_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1RA0RE_0LC0LB_0LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1RA_1LA0LE_0RC0RB_0RA1RG_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_669_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1RB_0RA1LE_0LA1LG_0LD1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1LB_0LA1RE_0RA1RG_0RD1RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1RB_1RE1RG_0RB---_0LB1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1LB_1LE1LG_0LB---_0RB1RG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_1LB---_1RG0RD_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1RB_0RB1LA_0RF---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1LB_0LB1RA_0LF---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_669_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LA---_1LG0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LB1RA_1RA---_1RG0RD_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
