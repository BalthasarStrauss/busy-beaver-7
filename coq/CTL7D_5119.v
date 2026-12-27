(* CTL7D_5119.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5119) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5119_00 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF0LG_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF0RG_1LA0RD_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5119_01 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF0LG_1RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF0RG_1LA0RD_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_02 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RE1LA_1RC0LC_0RF---_1RG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1LE1RA_1LC0RC_0LF---_1LG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_03 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LE1LD_1LA0LG_0LA0RF_0RC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1RE1RD_1RA0RG_0RA0LF_0LC1RF_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5119_04 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RA_1LE0RG_0RG0LF_0LA0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LA_1RE0LG_0LG0RF_0RA0RG_1LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5119_05 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RA_1LE0RG_1LB0LF_0LA0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LA_1RE0LG_1RB0RF_0RA0RG_1LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD1RF_1LE0LF_1RA1LC_1RE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD1LF_1RE0RF_1LA1RC_1LE0RG_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_07 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RF0LD_1RE0LA_0RC1RG_0LB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LF0RD_1LE0RA_0LC1LG_0RB1LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0LD_1RE0LB_1RA1RB_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0RD_1LE0RB_1LA1LB_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD1LB_0LE1LE_1LA0LG_1RC1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD1RB_0RE1RE_1RA0RG_1LC1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5119_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RB_1LA0LE_0LG0LF_1LC0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LB_1RA0RE_0RG0RF_1RC0RD_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LE1LC_1RF1LA_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RE1RC_1LF1RA_0LG0RF_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LE1LC_1RF1LA_0RG1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RE1RC_1LF1RA_0LG1LB_0LD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5119_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_1RD0RF_1RE1RB_1LA0LB_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1LD0LF_1LE1LB_1RA0RB_1LG0RD_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5119_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LG_1LF0RB_---1RF_1RD1RC_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RG_1RF0LB_---1LF_1LD1LC_0RA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5119_15 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LA_0LE1LD_0RA0LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RA_0RE1RD_0LA0RD_1LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_16 : ~halts (TM_from_str "1RB1LE_0LC0LE_1LA0RD_1LE0RF_1LB1RD_1RG0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_1RA0LD_1RE0LF_1RB1LD_1LG0LE_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_17 : ~halts (TM_from_str "1RB1LE_0LC0LF_0RG1RD_1LA---_0LF0LB_1RC1LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RF_0LG1LD_1RA---_0RF0RB_1LC1RE_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_18 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD1RG_1RE0LA_1LF0RG_---1LD_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0RD1LG_1LE0RA_1RF0LG_---1RD_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_19 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_0LD0RA_1LF---_1LG0LF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RC1LD_0RD0LA_1RF---_1RG0RF_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_20 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RE_0RA1LA_0LF0RD_0LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LE_0LA1RA_0RF0LD_0RD0RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_21 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1RF_1LB0RF_0LB0LE_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1LF_1RB0LF_0RB0RE_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5119_22 : ~halts (TM_from_str "1RB1LE_0RC1RA_0RD1LC_1LD1RB_1RG0LF_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0LD1RC_1RD1LB_1LG0RF_1RA0RE_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5119_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA0RC_1LF0LD_1LA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_0RA0LC_1RF0RD_1RA1RG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5119_24 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RE_0LD0LE_1LA0LA_1RG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LE_0RD0RE_1RA0RA_1LG0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
