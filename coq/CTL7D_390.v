(* CTL7D_390.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 390) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LB_1LE1LG_1LA0LE_0RA1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RB_1RE1RG_1RA0RE_0LA1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LC_1LE0RG_1RC1LF_1LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RC_1RE0LG_1LC1RF_1RA1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RA_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LA_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RA_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LA_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD---_1LF1LA_1LD0RG_1RE0RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD---_1RF1RA_1RD0LG_1LE0LA_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1RE1LE_1RF0LE_0RC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_1LE1RE_1LF0RE_0LC0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_0LD1LA_1RF1LE_0RB0RD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_0RD1RA_1LF1RE_0LB0LD_1RD0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1RE1LD_1RF1LA_0RG0RB_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1LE1RD_1LF1RA_0LG0LB_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_1LC1LE_1LF0LF_1LA0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD---_1RC1RE_1RF0RF_1RA0LD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_1LD1LE_1LF0LF_1LA0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD---_1RD1RE_1RF0RF_1RA0LD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_1LF1LA_1LD0RG_1RE0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD---_1RF1RA_1RD0LG_1LE0LA_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_1LF1LA_1LD0RG_1RE0RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD---_1RF1RA_1RD0LG_1LE0LA_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_390_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LD_1RF1LA_0LC1LE_---0LB_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0RD_1LF1RA_0RC1RE_---0RB_0LB1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_1RF1LE_1LA1LD_---1RD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_1LF1RE_1RA1RD_---1LD_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_0LF0LA_1LC0LG_0LB---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_0RF0RA_1RC0RG_0RB---_0RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_0LF0LA_1LC0LG_0LB---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_0RF0RA_1RC0RG_0RB---_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_16 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_1LF0LA_1LC0LG_0LB---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_1RF0RA_1RC0RG_0RB---_0RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_17 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_390_18 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LB_1LA1RF_0LA0LD_0RC0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RB_1RA1LF_0RA0RD_0LC0LB_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LC_1LA0RA_0LF0LF_0RB1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RC_1RA0LA_0RF0RF_0LB1RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA1LE_1LF0LD_0LA0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RA1RE_1RF0RD_0RA0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_390_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LD0LA_0RC1LF_0RF1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RD0RA_0LC1RF_0LF1RC_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_390_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LD0LA_0RC1LF_1RD1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RD0RA_0LC1RF_1LD1RC_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_390_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LD0LA_0RF1LF_1RD1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RD0RA_0LF1RF_1LD1RC_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_390_24 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD0RD_1LE1RB_1RB1LF_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1RD0LD_1RE1LB_1LB1RF_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
