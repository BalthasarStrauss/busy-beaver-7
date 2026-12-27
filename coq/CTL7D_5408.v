(* CTL7D_5408.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5408) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1RF0LE_0LC---_0LG0LB_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LB_1LF0RE_0RC---_0RG0RB_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_01 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0RA_1RB0LE_---0LF_0LC1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0LA_1LB0RE_---0RF_0RC1RG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_0RC0LE_1LA0LB_0LF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_0LC0RE_1RA0RB_0RF1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_0LF0LB_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_0RF0RB_1LG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_1LF0LE_0LF0LB_0RC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_1RF0RE_0RF0RB_0LC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RB_0LE0LF_---1LA_1LG0RB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD0LB_0RE0RF_---1RA_1RG0LB_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LC_---0RC_1RA1LF_0RG0RF_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RC_---0LC_1LA1RF_0LG0LF_1RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_1RF1LE_0LA0RD_1RB0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LE_1LF1RE_0RA0LD_1LB0LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5408_08 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LD0LD_1RE0LA_1RF1RG_0RC---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RD0RD_1LE0RA_1LF1LG_0LC---_0LB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1RD_1LA1RF_0RF0LG_1LD0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1LD_1RA1LF_0LF0RG_1RD0LC_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5408_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0LA0LB_1RF1LG_1RG0RD_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0RA0RB_1LF1RG_1LG0LD_0RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LE0LG_1LA1LE_---0RD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RE0RG_1RA1RE_---0LD_1RA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LE1RE_1LA1LE_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RE1LE_1RA1RE_---0LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5408_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0LA_1LE0RB_1RF1RE_1LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0RA_1RE0LB_1LF1LE_1RC0LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF0LD_1RA0LB_1RA1RD_0LG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RF0RD_1LA0RB_1LA1LD_0RG1RC_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_15 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG0LD_1RA0LB_0LF1RD_0RD---_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG0RD_1LA0RB_0RF1LD_0LD---_0RF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0RG_---1RE_1LA1LE_0RC1RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD0LG_---1LE_1RA1RE_0LC1LB_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LA0RA_1RC0LA_1RG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RA0LA_1LC0RA_1LG---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_18 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LF0RD_0RE1RB_1LA0RG_1LE0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RF0LD_0LE1LB_1RA0LG_1RE0RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_19 : ~halts (TM_from_str "1RB0LF_1LC---_1RD0LB_1RE0RC_1LF0RD_1LG0LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD0RB_1LE0LC_1RF0LD_1RG0RE_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5408_20 : ~halts (TM_from_str "1RB0LF_1LC---_1RF1LD_1RC0LE_0LC1RB_0RG0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LF1RD_1LC0RE_0RC1LB_0LG0RD_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_21 : ~halts (TM_from_str "1RB0LF_1LC0LC_---1RD_1RB0RE_1RF1RC_1LG1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_---1LD_1LB0LE_1LF1LC_1RG1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5408_22 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA1RD_0LE1LD_1LA0LG_0RA---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA1LD_0RE1RD_1RA0RG_0LA---_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5408_23 : ~halts (TM_from_str "1RB0LF_1LC1RB_---1RD_1LB0RE_1RF1RC_1LG1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---1LD_1RB0LE_1LF1LC_1RG1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5408_24 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA0RD_1RE1LE_0LB1RF_0RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA0LD_1LE1RE_0RB1LF_0LE1LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
