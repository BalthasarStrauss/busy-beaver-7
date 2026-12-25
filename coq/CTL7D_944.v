(* CTL7D_944.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 944) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0RE_1LA1LD_1RB0LF_1LG---_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD0LE_1RA1RD_1LB0RF_1RG---_0RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_944_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_0RD0LG_1LE0LG_0LD1RB_0RC---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_0LD0RG_1RE0RG_0RD1LB_0LC---_1RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LC1LD_0LE0LA_0RA0LG_1RD0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RC1RD_0RE0RA_0LA0RG_1LD0LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LG_1LE---_1LG0LF_0RC0LA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RG_1RE---_1RG0RF_0LC0RA_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_944_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LG_1RE0LB_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RG_1LE0RB_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_1LE0LG_0LA0LD_1RC0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_1RE0RG_0RA0RD_1LC0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_1LE0RE_1LA0LD_1RG0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_1RE0LE_1RA0RD_1LG0LC_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RC_0LE0LD_1RA0RC_1LG1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RG1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RC_1RA1LE_1LA0LD_1RG0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LC_1LA1RE_1RA0RD_1LG0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_944_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1LG_1LE0RG_1LF1RE_---0LA_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD1RG_1RE0LG_1RF1LE_---0RA_0RC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_944_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1LG_1RE0RG_1LF1RE_---0LA_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD1RG_1LE0LG_1RF1LE_---0RA_0RC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_11 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD---_1LE0LE_1RF0RA_1LG0RE_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_0RD---_1RE0RE_1LF0LA_1RG0LE_0LE1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0LF_0LE---_1RF1LE_1LG0LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_0RD0RF_0RE---_1LF1RE_1RG0RA_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_13 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LA_0LE1RD_---0LF_0RG0LC_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RA_0RE1LD_---0RF_0LG0RC_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_14 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LA_0LE1RD_---0LF_0RG0LC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RA_0RE1LD_---0RF_0LG0RC_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_15 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LA_0LE1RD_---0LF_1RF0LC_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RA_0RE1LD_---0RF_1LF0RC_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_16 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LA_0LE1RD_---0LF_1RF0LC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RA_0RE1LD_---0RF_1LF0RC_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_17 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LA_1RE0LG_0RF---_1RG0LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD0RA_1LE0RG_0LF---_1LG0RA_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_18 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LA_1RE0LG_0RF---_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD0RA_1LE0RG_0LF---_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_19 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LE_0LC0LD_1RF1LA_1LE1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD0RE_0RC0RD_1LF1RA_1RE1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_20 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD1RF_1RE0LD_1LE0LA_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD1LF_1LE0RD_1RE0RA_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_21 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD1RF_1RE0LD_1LE0LA_0RE0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD1LF_1LE0RD_1RE0RA_0LE0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_22 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0LG_0RE0RA_1RF---_1LC0LF_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1LD0RG_0LE0LA_1LF---_1RC0RF_1RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_23 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0RF_0RE1LG_1LA0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1LD0LF_0LE1RG_1RA0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_944_24 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0RF_0RE1LG_1LA1RD_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1LD0LF_0LE1RG_1RA1LD_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
