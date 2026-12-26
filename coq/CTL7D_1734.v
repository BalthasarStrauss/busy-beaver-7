(* CTL7D_1734.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1734) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_00 : ~halts (TM_from_str "1RB1RE_1RC0LG_1RD1RA_1LE---_0RE0LF_1RG1LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1LD1LA_1RE---_0LE0RF_1LG1RF_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_01 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1LE_1RE1LD_1RF0LC_1LE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1RE_1LE1RD_1LF0RC_1RE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_02 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RG_1RB1LE_1LD0LF_1LB0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1LG_1LB1RE_1RD0RF_1RB0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_03 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD---_1LG0LE_0LF1RF_1LG1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD---_1RG0RE_0RF1LF_1RG1RA_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_04 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LE_1LA1LB_1RG1LF_1RB0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RE_1RA1RB_1LG1RF_1LB0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LF_---1RE_0RB1LF_0LG0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RF_---1LE_0LB1RF_0RG0RC_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LF_1RA0RE_1RD1LC_0LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RF_1LA0LE_1LD1RC_0RG0RE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LF_1RA0RE_1RD1LC_1LG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RF_1LA0LE_1LD1RC_1RG0RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LF_1RA0RE_1RF1LC_0LG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RF_1LA0LE_1LF1RC_0RG0RE_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LC_0RF1LE_1LG0LF_1LC1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RC_0LF1RE_1RG0RF_1RC1RA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1734_10 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_0LF0LC_1LC0LB_1LA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RE_0RF0RC_1RC0RB_1RA1RG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LG_1RE0LD_1LF1RF_1RC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RG_1LE0RD_1RF1LF_1LC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RD_1RF0LE_1RA1RC_1LG---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LD_1LF0RE_1LA1LC_1RG---_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_13 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RE_1LF0LC_1LE0LB_1LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LE_1RF0RC_1RE0RB_1RG0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_14 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RE_1LF0LC_1LF0LB_1LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LE_1RF0RC_1RF0RB_1RG0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_15 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0LF_0LA1RB_1LC---_1LB1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD0RF_0RA1LB_1RC---_1RB1RG_0RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1734_16 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RA_1LA0LG_0RB0LF_---1LD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD0LA_1RA0RG_0LB0RF_---1RD_0RF0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_17 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RG_1LD1LE_0LF0LE_1RF0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD0LG_1RD1RE_0RF0RE_1LF0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_18 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RG_1LE1LF_1RA0LF_1LA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD0LG_1RE1RF_1LA0RF_1RA0RD_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_19 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LD0RA_0LG1LC_1LF1LA_0LA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_0RD0LA_0RG1RC_1RF1RA_0RA0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_20 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0LE_0LA0LC_0LC0RF_1RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1RD0RE_0RA0RC_0RC0LF_1LG0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_21 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD1RG_1RA0RE_1RD0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1RD1LG_1LA0LE_1LD0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_22 : ~halts (TM_from_str "1RB1RE_1RC0RB_1RD0LE_1LC1LF_1RG0LD_0LC1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1LD0RE_1RC1RF_1LG0RD_0RC1LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1734_23 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD0RA_1LF0RA_0LF0RA_1RA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD0LA_1RF0LA_0RF0LA_1LA1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1734_24 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RA_0LA1LE_0LG1RF_---0LD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LA_0RA1RE_0RG1LF_---0RD_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
