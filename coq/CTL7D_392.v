(* CTL7D_392.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 392) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF0RD_1RE0LC_1LC0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF0LD_1LE0RC_1RC0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF0RD_1RE0RF_1LD0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF0LD_1LE0LF_1RD0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_392_02 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD1LC_1LB1RE_1LF---_1LA0RG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LD1RC_1RB1LE_1RF---_1RA0LG_0RD1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD1RC_0RE0LG_1RF---_1LA0RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LD1LC_0LE0RG_1LF---_1RA0LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_04 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE0LD_1LB1LC_0RF1RC_1LD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE0RD_1RB1RC_0LF1LC_1RD1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1LA_1RE1RC_1LA0RD_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_0LD1RA_1LE1LC_1RA0LD_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LD1LB_1LE---_0RA0RF_1RE0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RD1RB_1RE---_0LA0LF_1LE0RG_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LE0RD_1LB0RA_1RD1LD_1LG---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RE0LD_1RB0LA_1LD1RD_1RG---_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_08 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LA_1LE1LB_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LD1RA_1RE1RB_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_---0RD_1RE1LA_1RF1RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---0LD_1LE1RA_1LF1LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_0RE1LA_1LF1LA_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_0LE1RA_1RF1RA_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RG1RE_1LC0RA_0LC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LG1LE_1RC0LA_0RC0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RG1RE_1LC0RA_0LC1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LG1LE_1RC0LA_0RC1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_392_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD1LC_1LE0RE_1LA0LG_---0LG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LD1RC_1RE0LE_1RA0RG_---0RG_1LC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1LA_0RC1LD_0LA1LE_1LC0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LE1RA_0LC1RD_0RA1RE_1RC0RG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_15 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_0LC---_1LC0RG_1LE0LB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_0RC---_1RC0LG_1RE0RB_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF1LD_1RD0LB_1RC1RA_1LG1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RF1RD_1LD0RB_1LC1LA_1RG1RA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_392_17 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD0LD_1LA1LD_0RC0RG_1RB1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LD0RD_1RA1RD_0LC0LG_1LB1LE_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_18 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LD1RD_1RC0RE_---1LF_1LA0LA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RD1LD_1LC0LE_---1RF_1RA0RA_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_19 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE1RD_1RE0LD_1LA0RA_1LE0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RE1LD_1LE0RD_1RA0LA_1RE0RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_20 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RB0RD_1RE---_1LA0LA_1RC0LA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LB0LD_1LE---_1RA0RA_1LC0RA_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_21 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD1RC_1LE0RB_---1LA_1LA1LB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LD1LC_1RE0LB_---1RA_1RA1RB_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_22 : ~halts (TM_from_str "1RB0LF_0LC1LB_1LD1LC_1RE1LF_---1RF_1RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1RD1RC_1LE1RF_---1LF_1LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_23 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LD_0RE0RG_1RF0LC_1LA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RD_0LE0LG_1LF0RC_1RA0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_392_24 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LD_0RE1RA_1LA0RB_0RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RD_0LE1LA_1RA0LB_0LE1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
