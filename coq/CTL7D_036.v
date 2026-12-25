(* CTL7D_036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 36) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_00 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD1LE_0LA1RE_1RC1RF_0RG0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD1RE_0RA1LE_1LC1LF_0LG0LD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_01 : ~halts (TM_from_str "1RB0LB_0RC1LB_0LD0RD_1LE0LA_0RF1LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_0RD0LD_1RE0RA_0LF1RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_02 : ~halts (TM_from_str "1RB0LB_0RC1LB_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_036_03 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD1RE_1RB0LC_0RG1RF_1LA1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD1LE_1LB0RC_0LG1LF_1RA1LC_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_04 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0LA_1RE1LG_1LF1RB_1LB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0RA_1LE1RG_1RF1LB_1RB1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_05 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_06 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD0RD_1LE0LA_0RF1LD_0RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_0RD0LD_1RE0RA_0LF1RD_0LA1LF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_08 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RE---_1RB0RF_1RG1LF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1LE---_1LB0LF_1LG1RF_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_09 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LD1RC_0RA0RE_1RG1RF_1RD---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RD1LC_0LA0LE_1LG1LF_1LD---_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_10 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD1LC_1RG0LE_1LD0RF_1LB0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_0RD1RC_1LG0RE_1RD0LF_1RB0LC_0LF---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_11 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0LE_0RF1LF_1RG0LC_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LE1RD_0LA0RE_0LF1RF_1LG0RC_0LD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_12 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_1LC0LC_0RG1RF_0RA0RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LE1RD_1RC0RC_0LG1LF_0LA0LD_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_13 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_1LC0LC_0RG1RF_0RA0RD_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LE1RD_1RC0RC_0LG1LF_0LA0LD_1RG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_14 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RE1LA_0LC1LD_1RF0RA_---0RG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0LE1RA_0RC1RD_1LF0LA_---0LG_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_15 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RF1LA_0LG1LE_0LC---_0RG1RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0LF1RA_0RG1RE_0RC---_0LG1LG_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_16 : ~halts (TM_from_str "1RB0LB_1LC0RA_---1LD_1RE0RA_0LF0LE_0RG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_---1RD_1LE0LA_0RF0RE_0LG0LA_1LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_17 : ~halts (TM_from_str "1RB0LB_1LC0RA_1LD0LB_0RE1LG_---0RF_1RG1RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1RD0RB_0LE1RG_---0LF_1LG1LF_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG1LD_1LE1RG_1RF0RD_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LG1RD_1RE1LG_1LF0LD_1RC1LA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_19 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA0LD_0RE0LC_1RA1RD_1LD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0RA0RD_0LE0RC_1LA1LD_1RD1LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_20 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_0RG1RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_0LG1LE_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_21 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_1RB1RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_1LB1LE_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_22 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_1RB1RE_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_1LB1LE_0LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_23 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_0LC---_1RF0RA_0RE1LF_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_0RC---_1LF0LA_0LE1RF_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_24 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_0LG1RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_0RG1LE_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
