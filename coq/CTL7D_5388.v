(* CTL7D_5388.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5388) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5388_00 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1RG_0LE0RB_1LF1LE_0RD0LB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1LG_0RE0LB_1RF1RE_0LD0RB_0LA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5388_01 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RG_1LE1RA_1LF1RE_1RC0LE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LG_1RE1LA_1RF1LE_1LC0RE_0LB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_02 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RG_1LE1LD_1LA0LC_0RA0RC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LG_1RE1RD_1RA0RC_0LA0LC_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RA1LC_0LD1LE_0RG1RF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LA1RC_0RD1RE_0LG1LF_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LC_1RF1LE_1RE0LF_0LC0RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RC_1LF1RE_1LE0RF_0RC0LA_0RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_05 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1LC_0LE1LD_1RF0RG_1RG1RF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RD1RC_0RE1RD_1LF0LG_1LG1LF_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5388_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RF0LD_0RE0LB_1LD1RC_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LF0RD_0LE0RB_1RD1LC_1LA0LG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5388_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RF0LD_0RE0LB_1RC1RC_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LF0RD_0LE0RB_1LC1LC_1LA0LG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_08 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD1RF_0RE---_1LE1LF_1RG1LB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0LD1LF_0LE---_1RE1RF_1LG1RB_1RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RB_0LE0LC_1LF0LG_1LB1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LB_0RE0RC_1RF0RG_1RB1RC_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RB_0LE0LC_1LF0LG_1LB1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LB_0RE0RC_1RF0RG_1RB1RC_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD0LC_1RE1RA_1LF0RG_1LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD0RC_1LE1LA_1RF0LG_1RC0RE_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_12 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RA_1RB0LE_---0LF_0LC1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LA_1LB0RE_---0RF_0RC1RG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_13 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RA_0LF0LE_---0RC_0RB1LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0LA_0RF0RE_---0LC_0LB1RG_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_14 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RE0RD_1LB1RA_1RC0RF_0RG---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_1LE0LD_1RB1LA_1LC0LF_0LG---_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_15 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LG0RD_1LE0LC_0RF1RA_1LD1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_1RG0LD_1RE0RC_0LF1LA_1RD1LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_16 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1RG_1LE1LD_0RD0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1LG_1RE1RD_0LD0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_17 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1RG_1LE1LD_0RF0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1LG_1RE1RD_0LF0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_18 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RE_1RE0LA_1RF---_0LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LE_1LE0RA_1LF---_0RG0LG_0RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_19 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RE_1RE1RE_1RF---_0LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LE_1LE1LE_1LF---_0RG0LG_0RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5388_20 : ~halts (TM_from_str "1RB0LB_0RC0RD_1RD0LE_0LC0RG_1LF1RG_---0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1LD0RE_0RC0LG_1RF1LG_---0RG_1RA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5388_21 : ~halts (TM_from_str "1RB0LB_0RC1LB_1LD1RF_1LE1LG_1RC1LA_0RB1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_1RD1LF_1RE1RG_1LC1RA_0LB1LC_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_22 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LD1RE_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RD1LE_1RF1RE_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5388_23 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE1LE_1LF1LE_0RB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE1RE_1RF1RE_0LB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5388_24 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LC1LA_1RA1RE_1RF1RG_0LF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RC1RA_1LA1LE_1LF1LG_0RF1RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
