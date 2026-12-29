(* CTL7D_6769.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6769) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_00 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LD_1LD0LE_0LF1LE_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RD_1RD0RE_0RF1RE_1LG---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LA1RD_1LF1RB_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0LD1RF_1RA1LD_1RF1LB_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_02 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RF_1LE0LA_1LA0LB_0RF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LF_1RE0RA_1RA0RB_0LF0LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6769_03 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LE1RD_1RC0LB_0RA0LA_1RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RE1LD_1LC0RB_0LA0RA_1LE0LG_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_04 : ~halts (TM_from_str "1RB0LD_0LC1RC_---0RD_1RE1LG_0RF0RE_1LF1RA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_---0LD_1LE1RG_0LF0LE_1RF1LA_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_05 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD0RD_0RE1LE_0LF1RA_1LD1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0RD0LD_0LE1RE_0RF1LA_1RD1RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6769_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1RE0LG_---1RF_1LA0RA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1LE0RG_---1LF_1RA0LA_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0LC_0RE0LF_1LF1RG_1LB---_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0RC_0LE0RF_1RF1LG_1RB---_0RG0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_08 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RE_1LA0LA_1LF1LB_---1LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LE_1RA0RA_1RF1RB_---1RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_09 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RF_1LA0LE_1RF0LG_0RA---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LF_1RA0RE_1LF0RG_0LA---_1RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA1LG_0LE0RF_1RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA1RG_0RE0LF_1LA---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6769_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0LC_1RA1LA_1RF---_0RG0RB_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0RC_1LA1RA_1LF---_0LG0LB_0RD1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0LB_0LE1RG_1RC1LF_1LE1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0RB_0RE1LG_1LC1RF_1RE1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_13 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RC1LA_0LA1RE_0RE1RF_1RG---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1LC1RA_0RA1LE_0LE1LF_1LG---_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_14 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_---1RC_1LB0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_---1LC_1RB0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_15 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0LG1RC_0RA0RF_---0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0RG1LC_0LA0LF_---0LG_0LB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_16 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0LG1RC_0RF0LC_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0RG1LC_0LF0RC_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_17 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0LG1RE_1RA0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0RG1LE_1LA0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_18 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0RG1RC_0RB0LF_1LB1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0LG1LC_0LB0RF_1RB1LD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_19 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RB1LA_1RF1LE_0LF---_1LG0RC_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0LB1RA_1LF1RE_0RF---_1RG0LC_1RD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6769_20 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LE1LA_0LC0LF_1RE1LF_0LG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_0RE1RA_0RC0RF_1LE1RF_0RG0LF_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_21 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LE1LA_1LF0LE_1RE0RB_0LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RE1RA_1RF0RE_1LE0LB_0RC1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_22 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE1RD_1LG0LE_---0RF_1RC1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE1LD_1RG0RE_---0LF_1LC1RF_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_23 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD1RD_1LG0LE_---0RF_1RC1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD1LD_1RG0RE_---0LF_1LC1RA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6769_24 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_1RE1LE_0LA0LE_1RG0RB_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LF_1LE1RE_0RA0RE_1LG0LB_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
