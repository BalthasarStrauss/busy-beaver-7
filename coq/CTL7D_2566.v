(* CTL7D_2566.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2566) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0RB_1LE1LC_1LF1LD_0LA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RB0LB_1RE1RC_1RF1RD_0RA1RE_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2566_01 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LF0LE_1LB0LC_1LB---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LB_1RF0RE_1RB0RC_1RB---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1RA---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1LA---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_03 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LC---_1RA1RD_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RC---_1LA1LD_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_04 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC1LD_0LE0LE_1RF1LE_1RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC1RD_0RE0RE_1LF1RE_1LA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_05 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LD1LA_0LE---_1LF0RF_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RD1RA_0RE---_1RF0LF_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0LE1LE_1LF0LB_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RD1RC_0RE1RE_1RF0RB_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RB_0LE1LD_1RF1LC_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA0LB_0RE1RD_1LF1RC_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_08 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD---_1LE0LE_1RB0LD_0LA0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD---_1RE0RE_1LB0RD_0RA0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_09 : ~halts (TM_from_str "1RB0RA_1LB0RC_1LE1RD_1RE0RA_0LF---_1LG0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_1RE1LD_1LE0LA_0RF---_1RG0LC_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2566_10 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RD1LB_1RF1RE_1RC1RE_0RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0LD1RB_1LF1LE_1LC1LE_0LA0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LB_1RE0LD_1LA1RF_1RG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1RD0RB_1LE0RD_1RA1LF_1LG0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LD_0LE0RF_1RA1LF_0LB0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1RD0RD_0RE0LF_1LA1RF_0RB0RA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_---1RD_0LE1LE_0LG1LF_0LD1LB_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_---1LD_0RE1RE_0RG1RF_0RD1RB_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE0LE_0LC1LC_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE0RE_0RC1RC_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_15 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_0LC1LC_1RA0RF_0RG---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LE0RD_0RC1RC_1LA0LF_0LG---_0RA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_16 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE0LD_0LC0LA_1RA0RF_1LE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LE0RD_0RC0RA_1LA0LF_1RE0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_17 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RD1LB_1LG0LE_0LF0LD_1RA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0LD1RB_1RG0RE_0RF0RD_1LA1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LD_0LE1RF_1LF0LE_1RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD1RD_0RE1LF_1RF0RE_1LG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_---0LF_1LD0LC_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RG0RD_1RA1RE_---0RF_1RD0RC_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE1RF_0LB0LE_1LG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE1LF_0RB0RE_1RG---_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0RD_1RC0LE_1LD0LF_1LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LA0LD_1LC0RE_1RD0RF_1RE1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2566_22 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RB_0LE0LA_0LG0LF_0RG1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1LB_0RE0RA_0RG0RF_0LG1RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2566_23 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LD1LB_0LE0LB_1RA0RF_1RG---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_1RD1RB_0RE0RB_1LA0LF_1LG---_1RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2566_24 : ~halts (TM_from_str "1RB0RB_0RC---_0RD0LF_1LE0LF_0LD1RA_1LG1LB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_0LD0RF_1RE0RF_0RD1LA_1RG1RB_1LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
