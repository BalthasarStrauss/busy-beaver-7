(* CTL7D_441.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 441) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_00 : ~halts (TM_from_str "1RB0LD_1LC0LD_1LA1LB_1LB0RE_0RF1RB_0RG1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_1RA1RB_1RB0LE_0LF1LB_0LG1RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_01 : ~halts (TM_from_str "1RB0LD_1LC0LD_1RD0LB_1RE1LB_0RF---_1LB0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_1LD0RB_1LE1RB_0LF---_1RB0LG_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_02 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LG0LD_1RE0LE_0RB1LA_0RD---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_0RG0RD_1LE0RE_0LB1RA_0LD---_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_03 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LG0LD_1RE0LE_0RB1LA_0RD---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1RG0RD_1LE0RE_0LB1RA_0LD---_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_04 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RE1LD_0LC0LA_0RF1RB_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LE1RD_0RC0RA_0LF1LB_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RB0RA_1LE1RE_1LF0LE_0RF0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LB0LA_1RE1LE_1RF0RE_0LF0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_06 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RB1RA_---1RE_1RF1LG_1LE1RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LB1LA_---1LE_1LF1RG_1RE1LB_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_441_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0LB_1RE1LF_0RA0LE_0LG---_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RD0RB_1LE1RF_0LA0RE_0RG---_0LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG0RA_1LA0LC_0RF1RF_1LD1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG0LA_1RA0RC_0LF1LF_1RD1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RA_0LC1LC_1RG1RF_1LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RA1LA_0RC1RC_1LG1LF_1RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_1LA0LF_1RB0RE_1LG---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD0RC_1RA0RF_1LB0LE_1RG---_1RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA0LB_1RG0RF_---1RB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RC_1RA0RB_1LG0LF_---1LB_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LG0LE_0RB1LA_1LA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF0LD_1RG0RE_0LB1RA_1RA---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_441_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LC1LD_0LE0LB_1LA---_1RG1LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RC1RD_0RE0RB_1RA---_1LG1RC_0LB1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1RE---_0RA1RG_1LB0RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_1LE---_0LA1LG_1RB0LE_1LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_441_15 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1RE0LE_0RA1LG_0LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_1LE0RE_0LA1RG_0RA0LE_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_16 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1RA_1LE1RC_1LB1LG_---1LD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1LA_1RE1LC_1RB1RG_---1RD_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_17 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RG0RA_0LE0LE_1LA0RG_1RC---_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LG0LA_0RE0RE_1RA0LG_1LC---_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_18 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE0LF_1LA0RC_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE0RF_1RA0LC_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_19 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE0LF_1LA1LE_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE0RF_1RA1RE_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_20 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA1LD_1RE0RA_0LC1LE_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA1RD_1LE0LA_0RC1RE_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_21 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1RA_1RF1LE_0LD1LD_0RA0LD_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1LA_1LF1RE_0RD1RD_0LA0RD_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_22 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RD0LB_1RE0RC_1LF0RC_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LD0RB_1LE0LC_1RF0LC_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_23 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LD1LC_0LE0LA_1RE0RF_1RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_1RD1RC_0RE0RA_1LE0LF_1LA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_441_24 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
