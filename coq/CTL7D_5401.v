(* CTL7D_5401.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5401) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1LD_1LE1LD_0RA1LF_0LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RB1RD_1RE1RD_0LA1RF_0RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_01 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1LD_1LE1LD_0RA1LF_1LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RB1RD_1RE1RD_0LA1RF_1RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LB_1LE1LD_0RA1LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0RB_1RE1RD_0LA1RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_03 : ~halts (TM_from_str "1RB1RA_0RC1RD_0LD1RA_1LE0LG_---1LF_1RA0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_0RD1LA_1RE0RG_---1RF_1LA0RD_0RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_04 : ~halts (TM_from_str "1RB1RA_1LC---_1LD0LD_1LE0LA_0RF0RD_0RG1RF_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RD0RD_1RE0RA_0LF0LD_0LG1LF_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD1LC_1LA1LG_1RF1RE_---0RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD1RC_1RA1RG_1LF1LE_---0LA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE1LG_0LC1LE_0RA1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE1RG_0RC1RE_0LA1LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_07 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RE0RD_1LF1RC_0LD1RG_0RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RD_0LE0LD_1RF1LC_0RD1LG_0LA0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_08 : ~halts (TM_from_str "1RB1RA_1LC1RD_1RA0LD_0LE0LF_1LF0LG_1LB0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1LA0RD_0RE0RF_1RF0RG_1RB0LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5401_09 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD1LB_---0RA_1LE0RF_0RB1RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD1RB_---0LA_1RE0LF_0LB1LG_0RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_10 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LD1RG_1LA1LE_---1LF_1RA0LC_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_0RD1LG_1RA1RE_---1RF_1LA0RC_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LF_0RA1LE_---0RF_1LC1RF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RF_0LA1RE_---0LF_1RC1LF_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5401_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1LC_---1LE_0RA0LF_0LG0RA_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1RC_---1RE_0LA0RF_0RG0LA_1LG0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_13 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LC0LD_0LE1LD_1RA0RF_0RG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_1RC0RD_0RE1RD_1LA0LF_0LG1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1LE1RD_1LB0LD_---0RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1RE1LD_1RB0RD_---0LA_1RC0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_15 : ~halts (TM_from_str "1RB1RB_0LC0RG_0LA1LD_1LE1LC_1RF0LE_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LG_0RA1RD_1RE1RC_1LF0RE_1RD1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5401_16 : ~halts (TM_from_str "1RB1RB_0LC1RC_0RE1LD_1LC1LG_1RA1RF_---0RE_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LC_0LE1RD_1RC1RG_1LA1LF_---0LE_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5401_17 : ~halts (TM_from_str "1RB1RB_0RC1RA_0RD1LD_1LE0LG_1LF0LB_1LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LA_0LD1RD_1RE0RG_1RF0RB_1RG---_0LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_18 : ~halts (TM_from_str "1RB1RB_1LC0LD_---1LD_0LE1RF_1LA1LG_0RA1RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RD_---1RD_0RE1LF_1RA1RG_0LA1LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_19 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1LG1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_20 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RF_1LA1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_21 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LF0LF_0RG1LB_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RF0RF_0LG1RB_1LG1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_22 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_23 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LF_1LA0LF_0RG1LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RF_1RA0RF_0LG1RB_1LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5401_24 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1RG_1LA0LF_0RG1LB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1LG_1RA0RF_0LG1RB_1LA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
