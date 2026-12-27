(* CTL7D_3419.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3419_00 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD1LB_1LE1RG_1LF0LF_---0LA_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_0LD1RB_1RE1LG_1RF0RF_---0RA_0LA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3419_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RB_1LA0LG_---0LF_0LG1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD0LB_1RA0RG_---0RF_0RG1RF_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_02 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RB_1LF0LE_1LC0LE_1RF0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LB_1RF0RE_1RC0RE_1LF0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_03 : ~halts (TM_from_str "1RB1RF_0LC0LA_---1LD_1RE1LG_0RF0RD_1LF0LD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_---1RD_1LE1RG_0LF0LD_1RF0RD_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_04 : ~halts (TM_from_str "1RB1RF_0LC0LE_0LF1LD_0RE1LE_1RA1LB_1RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_0RF1RD_0LE1RE_1LA1RB_1LA1RG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_05 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LD1LC_0RE0LC_0RA1RE_1RG0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0RD1RC_0LE0RC_0LA1LE_1LG0RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_06 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1LD_1LE1LC_1RF0LE_1LG1RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_---1RD_1RE1RC_1LF0RE_1RG1LG_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_07 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RE0RD_1RC0LF_1LF1RG_1LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LE0LD_1LC0RF_1RF1LG_1RD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_0RE1LG_0RB0RC_1RA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_0LE1RG_0LB0LC_1LA1RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_09 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB---_0RA0RG_1LG1LE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB---_0LA0LG_1RG1RE_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_10 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_1LE0LC_1RA1LD_1LC1RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LG_1RE0RC_1LA1RD_1RC1LG_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_11 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD1RF_0LE0LD_1LB1LE_1LF1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD1LF_0RE0RD_1RB1RE_1RF1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD1LD_1LE0LC_1RA0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_0RD1RD_1RE0RC_1LA0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_13 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3419_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD0LA_1LE0RF_1RF0LC_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_0RD0RA_1RE0LF_1LF0RC_0LA0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_15 : ~halts (TM_from_str "1RB1RF_0RC1RE_0RD1RB_1LE---_1RF0RC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_0LD1LB_1RE---_1LF0LC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_16 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3419_17 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_0RE0LD_0LB1RA_0RD1RG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RD1RC_0LE0RD_0RB1LA_0LD1LG_1LC0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_18 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD0RB_0RG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD0LB_0LG---_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3419_19 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1RC_1RE0LB_0RE0RA_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1LC_1LE0RB_0LE0LA_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LG0LD_1LE0LE_1RB0LF_1RB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RG0RD_1RE0RE_1LB0RF_1LB0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_21 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG1LE_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RE1RD_1RA---_0LA1RF_0RG1RE_0RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA1LD_0RE1LC_---1LA_0LC1RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LA1RD_0LE1RC_---1RA_0RC1LG_0LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_23 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_0LC1RE_0RA0LF_0RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LE1RD_0RC1LE_0LA0RF_0LD0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3419_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1RA1LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1LA1RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
