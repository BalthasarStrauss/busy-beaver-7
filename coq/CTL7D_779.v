(* CTL7D_779.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 779) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1RB0LD_0RG1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1LB0RD_0LG1LA_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_01 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LE0LE_1RB0LF_0RD0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1RE0RE_1LB0RF_0LD0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_02 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0LE_1RE0LA_1LF0RD_1LD0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0RB0RE_1LE0RA_1RF0LD_1RD0RG_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE0LE_1RB0LF_0RC0LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE0RE_1LB0RF_0LC0RE_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_04 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LE1RD_0RE0RG_1LF0RA_1LD1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1RE1LD_0LE0LG_1RF0LA_1RD1RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LB1LA_1RE0RB_1RA1RF_1RG---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RB1RA_1LE0LB_1LA1LF_1LG---_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_06 : ~halts (TM_from_str "1RB0LA_0LC1LE_1LG0RD_1LA0RC_---0LF_1LG0LE_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RE_1RG0LD_1RA0LC_---0RF_1RG0RE_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_07 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD0RA_1LE1RG_0LF1LD_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD0LA_1RE1LG_0RF1RD_1RA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_08 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_09 : ~halts (TM_from_str "1RB0LA_0RC0RD_0RD1LE_1LB0RA_0LF---_1LG0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0LD1RE_1RB0LA_0RF---_1RG0RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_10 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD0RA_1LE1RE_1LF0LD_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RD0LA_1RE1LE_1RF0RD_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_11 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD0RA_1LE1RE_1LF0LD_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD0LA_1RE1LE_1RF0RD_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD1LA_1RE1RD_1RF0LG_1LA---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1LD1RA_1LE1LD_1LF0RG_1RA---_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_779_13 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD0LC_1LE0RD_1RG1LF_1LB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_1LD0RC_1RE0LD_1LG1RF_1RB1RG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_779_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_0RE---_1RF0LC_1RG0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_0LE---_1LF0RC_1LG0RG_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_15 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA1RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_16 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LG_1RE1LD_0LF0RA_0LC1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RG_1LE1RD_0RF0LA_0RC1RF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_17 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RE_1LE0RB_0RA0LF_0LE0LG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LE_1RE0LB_0LA0RF_0RE0RG_1LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_18 : ~halts (TM_from_str "1RB0LA_1RC0LC_0LD0RG_1RE1LD_1RF0RF_1LA0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_0RD0LG_1LE1RD_1LF0LF_1RA0LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_19 : ~halts (TM_from_str "1RB0LA_1RC0LD_0RD---_0RE0LG_1RF0RA_1LD0RG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_0LD---_0LE0RG_1LF0LA_1RD0LG_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_20 : ~halts (TM_from_str "1RB0LA_1RC0RB_1LD1RG_1RA0RE_1RD0LF_1LE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_1RD1LG_1LA0LE_1LD0RF_1RE0RE_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_21 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD0RF_1RE1LD_1RA0LE_1RG0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0RD0LF_1LE1RD_1LA0RE_1LG0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_22 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_1RF1LE_1RF0LB_---0RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_1LF1RE_1LF0RB_---0LA_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_23 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0LB_1LE0LD_0RE0LF_1RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD0RB_1RE0RD_0LE0RF_1LF1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_779_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RG_1LF1LE_---1LD_0LG0LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LG_1RF1RE_---1RD_0RG0RF_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
