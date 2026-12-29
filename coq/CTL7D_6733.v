(* CTL7D_6733.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6733) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6733_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LF_1RE0RC_0LA1RG_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0RF_1LE0LC_0RA1LG_1RA0RA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_01 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD---_1RE0LE_1LA1RC_0LA0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD---_1LE0RE_1RA1LC_0RA0RG_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_02 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RG_1RE0LE_1LA1RC_0LA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD1LG_1LE0RE_1RA1LC_0RA1RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_03 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LA_1LE0LD_1RA0LD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RA_1RE0RD_1LA0RD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0RG_1LA0RA_1LE1LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE0LG_1RA0LA_1RE1RE_1RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0RG_1LA0RA_1LE1RF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE0LG_1RA0LA_1RE1LF_1RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0RG_1RE0RC_1RF1LB_1LA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0LG_1LE0LC_1LF1RB_1RA0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6733_07 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RG_0RE0LA_1LE1LF_0RD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0LG_0LE0RA_1RE1RF_0LD0RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_08 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RG_1LD1LE_0LF1LE_0LA0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LG_1RD1RE_0RF1RE_0RA0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6733_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RF_1LE1RD_0LA1LE_1RA1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LF_1RE1LD_0RA1RE_1LA1RB_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_10 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LE0RD_1LB0RC_1RD1LF_0LA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1RE0LD_1RB0LC_1LD1RF_0RA1LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6733_11 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RE0LD_1RE---_1RF1RG_1LA0RE_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RF_1LE0RD_1LE---_1LF1LG_1RA0LE_1RB1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RE1LD_0LE0LF_1RA0RC_0LA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0LE1RD_0RE0RF_1LA0LC_0RA0RF_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_0RB---_0RF0RC_1LB1RF_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0RD_0LB---_0LF0LC_1RB1LF_0LF0RB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_14 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE0LD_1LC0LG_1RA1LD_0RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE0RD_1RC0RG_1LA1RD_0LA0RF_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6733_15 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LE0RD_1LC0RC_1LF1LA_1RB0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RE0LD_1RC0LC_1RF1RA_1LB0RA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6733_16 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD0LD_1LE0RD_1LA1LC_---1RD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1LD0RD_1RE0LD_1RA1RC_---1LD_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_17 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0RE0LG_0RF0LF_1RG0LA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0LE0RG_0LF0RF_1LG0RA_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_18 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_1LE1LF_0LE1RD_0LA0LF_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_1RE1RF_0RE1LD_0RA0RF_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_19 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0LC_1RE---_1LG1RF_1LA0RE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0RC_1LE---_1RG1LF_1RA0LE_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_20 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD1RF_1LE---_0LA0RA_1RE0RF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_0LD1LF_1RE---_0RA0LA_1LE0LF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_21 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RF_1LE1LC_0LA0LD_1RD0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LF_1RE1RC_0RA0RD_1LD0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_22 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0LD1RE_0RE1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0RD1LE_0LE1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_23 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0LD1RE_0RE1RF_0RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0RD1LE_0LE1LF_0LG---_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6733_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF---_1LG0LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF---_1RG0RB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
