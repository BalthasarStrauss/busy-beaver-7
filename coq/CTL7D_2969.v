(* CTL7D_2969.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2969) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_00 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD1RG_1LE1LD_0LF1LA_0RB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD1LG_1RE1RD_0RF1RA_0LB1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2969_01 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD1RA_1LD1LB_0RF0RD_1RB0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD1LA_1RD1RB_0LF0LD_1LB0LG_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_02 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RF_1LA1RD_---1LD_1RA0LG_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LF_1RA1LD_---1RD_1LA0RG_1LG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_03 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD0LD_1RG1LE_1LF1LB_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RD0RD_1LG1RE_1RF1RB_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_04 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0RG_0LB0LE_1RD0LF_1RG1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0LG_0RB0RE_1LD0RF_1LG1RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_05 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RF_1RF1LE_1RG0LD_1LG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LF_1LF1RE_1LG0RD_1RG---_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_06 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RD_0RG1LE_1LG1LB_---0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1LD_0LG1RE_1RG1RB_---0RD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_07 : ~halts (TM_from_str "1RB0RF_0LC0RE_0LD1LC_0RA0LF_1RA1LA_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_0RD1RC_0LA0RF_1LA1RA_1LG0RC_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_08 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RD1LC_1RA1LE_1RC0LF_1RG0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1LD1RC_1LA1RE_1LC0RF_1LG0RE_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2969_09 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RB1LC_1RE0RF_1LD1LC_1RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1LB1RC_1LE0LF_1RD1RC_1LG1RB_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_10 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_1LA1LG_1RB1RA_1LB0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1RC_1RA1RG_1LB1LA_1RB0RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_11 : ~halts (TM_from_str "1RB0RF_0LC1RF_---1LD_1LE1RA_1RA0LG_1LB1RG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_---1RD_1RE1LA_1LA0RG_1RB1LG_0LD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_12 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1RC0RE_1LF0RA_0LC0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE0RD_1LC0LE_1RF0LA_0RC0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_13 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0RA_1LE0LD_1RA0LD_1RA---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD0LA_1RE0RD_1LA0RD_1LA---_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_14 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LF_1LB0LB_1LD0LE_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0RF_1RB0RB_1RD0RE_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_15 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LD_1LC1LE_1RA0LE_0RG---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0RD_1RC1RE_1LA0RE_0LG---_0RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2969_16 : ~halts (TM_from_str "1RB0RF_1LC---_0LA0LD_1LE0RC_1RA0LD_1RG1LE_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA0RD_1RE0LC_1LA0RD_1LG1RE_0LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_17 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_1LB0RE_1RA0LC_0LE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LD0RB_1RB0LE_1LA0RC_0RE0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_18 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LD_0RE0LA_1LB---_0RG0RB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD0RD_0LE0RA_1RB---_0LG0LB_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG0LD_1LE0LE_1LF0LB_1RB0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG0RD_1RE0RE_1RF0RB_1LB0RE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0LC1LG_1LA0RE_1RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0RC1RG_1RA0LE_1LE1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_21 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG1LD_1RE0LD_1RA0LE_1LF1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LG1RD_1LE0RD_1LA0RE_1RF1LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2969_22 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RD0LC_0RE0RF_0LE1LC_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LD0RC_0LE0LF_0RE1RC_1LA1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_23 : ~halts (TM_from_str "1RB0RF_1LC0RD_---1LA_1LG0RE_1RA1RC_1RF0LD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_---1RA_1RG0LE_1LA1LC_1LF0RD_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2969_24 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0RE1LB_---0RF_1RG0LB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0LE1RB_---0LF_1LG0RB_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
