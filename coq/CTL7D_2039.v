(* CTL7D_2039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2039) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LC_1LA0LE_0RC1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RC_1RA0RE_0LC1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LA0LD_1RE0LC_1LB---_0RE1RA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RA0RD_1LE0RC_1RB---_0LE1LA_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LA1LD_0LE1LB_1RA0LC_0RD1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RA1RD_0RE1RB_1LA0RC_0LD1LE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0LC_0LE0LA_0LF---_1LA1RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0RC_0RE0RA_0RF---_1RA1LA_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0LC_1LE0LA_0RB---_1LA1RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0RC_1RE0RA_0LB---_1RA1LA_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0LC_1LE0LA_0RB---_1LA1RA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0RC_1RE0RA_0LB---_1RA1LA_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0LC_1RE0LF_0RD1RA_1LD0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0RC_1LE0RF_0LD1LA_1RD0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LC_1LE0LA_1RF1LG_---0RA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RC_1RE0RA_1LF1RG_---0LA_0RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_0RE1LB_1RA1RD_---0LB_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_0LE1RB_1LA1LD_---0RB_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_0RE1LB_1RA1RD_---0LB_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_0LE1RB_1LA1LD_---0RB_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_0RE1LB_1RA1RD_---0LB_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_0LE1RB_1LA1LD_---0RB_0LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA0RF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA1LB_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA1LB_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0RD_1RA0RB_1LF0RC_0LD0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0LD_1LA0LB_1RF0LC_0RD0RC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_15 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0RD_0LA1LE_0LF---_1LB0LF_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA0LD_0RA1RE_0RF---_1RB0RF_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0RD_1LB1LE_0LF---_1RD0LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA0LD_1RB1RE_0RF---_1LD0RD_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_17 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RD1LC_1RA0LE_1LA1LE_1RD0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LD1RC_1LA0RE_1RA1RE_1LD0RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2039_18 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0LD_1LC1LB_---1RA_1RG1RC_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LE0RD_1RC1RB_---1LA_1LG1LC_0RG0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LD_0RE1LA_0LC1RA_1LC0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RD_0LE1RA_0RC1LA_1RC0LC_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1LC_1LE---_1LF1LG_0LG0RE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1RC_1RE---_1RF1RG_0RG0LE_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2039_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1LC_1LE0LG_0LF---_1RA0LF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1RC_1RE0RG_0RF---_1LA0RF_1RC0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2039_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RC_1RE0LD_0RB0LA_1RG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LC_1LE0RD_0LB0RA_1LG0RE_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2039_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RC_1RE0LD_0RB0LA_1RG1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LC_1LE0RD_0LB0RA_1LG1RC_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2039_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RD_1RG0LE_1RD1LF_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LD_1LG0RE_1LD1RF_1RC1RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
