(* CTL7D_6872.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6872) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RF1LD_1RE1LF_1RC0RE_0LA1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LF1RD_1LE1RF_1LC0LE_0RA1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_01 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_0LA1RE_1RF1RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_0RA1LE_1LF1LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1LF1RE_0RD0RD_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1RF1LE_0LD0LD_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_1RB---_1LE0RB_1RG1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA1RD_1LB---_1RE0LB_1LG1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6872_04 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_0LE1RC_1RA1LE_0LE0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_0RE1LC_1LA1RE_0RE0RD_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA1LG_1LD1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA1RG_1RD1RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_06 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD1LG_1LE1LD_1RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0RD1RG_1RE1RD_1LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_07 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RA_1RE0RG_1LB---_1LB1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1LA_1LE0LG_1RB---_1RB1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_08 : ~halts (TM_from_str "1RB0LF_1RC0LG_0LD0LB_1LE1LD_1RF0LC_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0RD0RB_1RE1RD_1LF0RC_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_1LE0LA_1RG0LD_0LE0RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_1RE0RA_1LG0RD_0RE0LC_0LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_10 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0LF_1RE0LE_1LA0RG_0LA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0RF_1LE0RE_1RA0LG_0RA1RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0RG_1RF1LB_1LA0LF_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE0LG_1LF1RB_1RA0RF_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6872_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LA_---1LE_1RF0LE_1LA0LD_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0RA_---1RE_1LF0RE_1RA0RD_0LG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_13 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LF_1LE1LD_0RC0LC_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RF_1RE1RD_0LC0RC_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_14 : ~halts (TM_from_str "1RB0LG_0LC---_0RA0LD_1RE0LA_1LE0LF_1RG1LD_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0LA0RD_1LE0RA_1RE0RF_1LG1RD_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_15 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LA---_0RF0RC_1LB1RF_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0RD_1RA---_0LF0LC_1RB1LF_0LF0RB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_16 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LF0RD_1LE0RC_0RB0LA_1RD0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1RF0LD_1RE0LC_0LB0RA_1LD0RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_17 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LA0LD_1RE0RF_1RB0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LE1RD_1RA0RD_1LE0LF_1LB0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6872_18 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LE0RD_1LC0RC_1LF1LA_0RE0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RE0LD_1RC0LC_1RF1RA_0LE0RA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_19 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD1RF_1LE1LC_0LA0LD_1RD0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1RD1LF_1RE1RC_0RA0RD_1LD0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6872_20 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RF_1RE1LB_---0RF_1RA1RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LF_1LE1RB_---0LF_1LA1LC_1RF0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6872_21 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_1RE1RG_1RA0RF_---0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_1LE1LG_1LA0LF_---0LD_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6872_22 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RC_1LE1RB_1LF0RE_1LA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0LC_1RE1LB_1RF0LE_1RA1RG_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_23 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LA_0RD1RE_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1RA_0LD1LE_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6872_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD0LE_0RD1RA_1LF1RD_0RC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD0RE_0LD1LA_1RF1LD_0LC0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
