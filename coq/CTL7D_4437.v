(* CTL7D_4437.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4437) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RG1RD_1LE0RD_0LE1LF_1LA0LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LG1LD_1RE0LD_0RE1RF_1RA0RF_0RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4437_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_1LE1RD_0LG1LF_0LB0LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_1RE1LD_0RG1RF_0RB0RE_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_02 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_0LD1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_0RD1RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_03 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LF0LD_1RE---_0RE0RB_1RG1LA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RF0RD_1LE---_0LE0LB_1LG1RA_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_04 : ~halts (TM_from_str "1RB0LA_1LC0LG_---0LD_1RE---_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_---0RD_1LE---_0LE1LF_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_05 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RF_0LD0LE_1LA1LE_0RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LF_0RD0RE_1RA1RE_0LG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_06 : ~halts (TM_from_str "1RB0LB_0LC1RC_0RD1RD_1LE1RB_0LG0LF_1LA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LC_0LD1LD_1RE1LB_0RG0RF_1RA1RF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RA1LC_0RE1RA_1RF0LD_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LA1RC_0LE1LA_1LF0RD_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_08 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LA1LD_1LC0RE_---0RF_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_0RA1RD_1RC0LE_---0LF_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_---0LC_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0LD_---0RC_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LA1LD_0RF1RG_---1LB_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RA1RD_0LF1LG_---1RB_0LB1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4437_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RB_0RC0LE_0LA1LD_0LG0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LB_0LC0RE_0RA1RD_0RG0LC_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_12 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0LG_1RF0LE_---1LF_1LD1RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD0RG_1LF0RE_---1RF_1RD1LA_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_13 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD1LA_1LE0LD_1RF---_0RF1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1RD1RA_1RE0RD_1LF---_0LF1LG_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_14 : ~halts (TM_from_str "1RB0RC_0RC0RB_0LD1RG_1LD0LE_1LF---_0LA1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_0RD1LG_1RD0RE_1RF---_0RA1RE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4437_15 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RD0LC_1LE0RF_1RA0LB_1RG---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LD0RC_1RE0LF_1LA0RB_1LG---_0LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_16 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD1RB_0LA0RB_1LF---_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LD1LB_0RA0LB_1RF---_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_17 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF1LD_1RD1LE_1RC1LB_1LC1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF1RD_1LD1RE_1LC1RB_1RC1LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_18 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RD0LD_1RE0LB_0LA0RF_0RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1LD0RD_1LE0RB_0RA0LF_0LG1LC_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_19 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LB_1LD0LB_1RF0RG_1LE0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD1RB_1RD0RB_1LF0LG_1RE0LA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_20 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RG1LD_0LE0LD_1LF0LC_0RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1LG1RD_0RE0RD_1RF0RC_0LF0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_21 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RE_1LE0LD_0RE1RB_1RG---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LE_1RE0RD_0LE1LB_1LG---_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_22 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LF_0RE0RB_1LA---_1LG0LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1RF_0LE0LB_1RA---_1RG0RA_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_23 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LA_1RE0RD_0LB0LG_0LE1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RA_1LE0LD_0RB0RG_0RE1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4437_24 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LE_1LC0RF_1RA0LE_0RF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1RE_1RC0LF_1LA0RE_0LF0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
