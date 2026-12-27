(* CTL7D_3757.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3757) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG1LD_0LE---_1LA1LB_0RG0LC_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG1RD_0RE---_1RA1RB_0LG0RC_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LD_1RE0LC_1RB0RD_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RD_1LE0RC_1LB0LD_1LA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD1LB_1LE1LG_1RE0RA_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD1RB_1RE1RG_1LE0LA_0LA0RB_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_03 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LD0LB_0RA1RE_0RF1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1RD0RB_0LA1LE_0LF1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_04 : ~halts (TM_from_str "1RB1LE_1LC1LF_---0LD_1LE1RG_1LA0LB_1RG1RE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_---0RD_1RE1LG_1RA0RB_1LG1LE_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_05 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA1LD_1LC0RC_---0LF_1RG0LA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LA1RD_1RC0LC_---0RF_1LG0RA_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3757_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RA_0RE1RG_1LF1LE_0LB0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LA_0LE1LG_1RF1RE_0RB0LC_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_07 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD1LF_1RE1LG_0LF0RG_---1LA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD1RF_1LE1RG_0RF0LG_---1RA_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1RE_1LB1LD_0RG1RF_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1LE_1RB1RD_0LG1LF_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3757_09 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD0RF_0LE---_1LA1LB_1RC1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_0LD0LF_0RE---_1RA1RB_1LC1LG_1RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_0LA1LD_0RG0LF_1LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_0RA1RD_0LG0RF_1RG0RA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LA0LA_0LB0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RA0RA_0RB0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RD_1RG1LE_0LA1LF_0RC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LD_1LG1RE_0RA1RF_0LC1RA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_13 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD1RG_---0LA_1RA1LF_0RD0LE_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD1LG_---0RA_1LA1RF_0LD0RE_0RG0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RF_0RE0LB_1RF0LA_0LB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD0LF_0LE0RB_1LF0RA_0RB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_15 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LF_1LE1LD_1RF0LC_0RA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RF_1RE1RD_1LF0RC_0LA0RG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_16 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RG_1LA0LA_1RA0LD_1RC---_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LG_1RA0RA_1LA0RD_1LC---_0LG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_17 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LA1LA_1LA0LD_0RC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LE_1RA1RA_1RA0RD_0LC0LG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_18 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_19 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RG_1LE0RE_1LA0LA_1RA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1LG_1RE0LE_1RA0RA_1LA0RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_20 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD0LD_1RE1LG_1LA0LB_0RE1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LD0RD_1LE1RG_1RA0RB_0LE1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_21 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RA0LD_1LA1LC_0RB0LA_0LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1LA0RD_1RA1RC_0LB0RA_0RG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_22 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_1RE0LC_0RF0RD_1LG0LD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LG_1LE0RC_0LF0LD_1RG0RD_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_23 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD0RA_1RE---_1LF1RC_1RE1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD0LA_1LE---_1RF1LC_1LE1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3757_24 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1RA_1RE---_0LA1LG_1LE0RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1LA_1LE---_0RA1RG_1RE0LG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
