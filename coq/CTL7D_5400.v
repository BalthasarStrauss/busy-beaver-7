(* CTL7D_5400.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5400) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_00 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RD_1LE0RG_0LA1RA_1LB0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LD_1RE0LG_0RA1LA_1RB0RD_0LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5400_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0LE_1LB0RC_0RB0LA_0RG---_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0RE_1RB0LC_0LB0RA_0LG---_1RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_02 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LA1LA_0LE1RE_---1RF_1LC0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_0RA1RA_0RE1LE_---1LF_1RC0LG_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_03 : ~halts (TM_from_str "1RB1LG_0LC1RD_0RF0LD_1RE0LG_0LF---_1RG1RA_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_0LF0RD_1LE0RG_0RF---_1LG1LA_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5400_04 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE1RA_1LA1LG_0RG1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE1LA_1RA1RG_0LG1LD_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5400_05 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1RF_1LE0RF_---1LB_1LA1RD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0RD1LF_1RE0LF_---1RB_1RA1LD_0RF1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_06 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD1RC_1RE1RB_0LE0RF_1RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1LD1LC_1LE1LB_0RE0LF_1LG---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5400_07 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0LA_0RB0LG_1LE0LF_1RA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD0RA_0LB0RG_1RE0RF_1LA1LF_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0RD_1RE1RG_0LF---_1RC1LA_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0LD_1LE1LG_0RF---_1LC1RA_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_09 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0RD_1LA1RE_1RF1RC_1RG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0LD_1RA1LE_1LF1LC_1LG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5400_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LB_1RA0RE_0RF---_1RG1LD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RB_1LA0LE_0LF---_1LG1RD_1LF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LE0LE_1RF1LA_1RA0RC_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RE0RE_1LF1RA_1LA0LC_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_12 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1LA0LG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1RA0RG_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1RG1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1LG1RA_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_14 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1RG1LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1LG1RA_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_15 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LF1RE_1RF0RC_1LA1LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RF1LE_1LF0LC_1RA1RA_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_16 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0LD_1LC0LA_1LA0LF_0RB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RE0RD_1RC0RA_1RA0RF_0LB0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5400_17 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0LF_1LB0RE_0LF1RC_0RC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD0RF_1RB0LE_0RF1LC_0LC0RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_18 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD---_0RG0LE_1LE0LF_1RD1LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD---_0LG0RE_1RE0RF_1LD1RF_1RA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_19 : ~halts (TM_from_str "1RB1RA_0LB1RC_0LD0RG_1LE1LC_1LF0LE_0RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB1LC_0RD0LG_1RE1RC_1RF0RE_0LA0RC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_20 : ~halts (TM_from_str "1RB1RA_0LC0LB_0LF0RD_1RE---_1LB1RG_1RF0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_0RF0LD_1LE---_1RB1LG_1LF0RC_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5400_21 : ~halts (TM_from_str "1RB1RA_0LC1LE_1LD0RB_0RA1LC_0RF0RG_---1RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_1RD0LB_0LA1RC_0LF0LG_---1LE_0LB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_22 : ~halts (TM_from_str "1RB1RA_0LC1LF_1LD1LB_1LE0LD_0RA0LB_0RF0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RF_1RD1RB_1RE0RD_0LA0RB_0LF0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_23 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RF_0LE1LF_1RA1RB_1LD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1LF_0RE1RF_1LA1LB_1RD0LG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5400_24 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB1RD_1LE0RG_0LF1LD_1RA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RB1LD_1RE0LG_0RF1RD_1LA1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
